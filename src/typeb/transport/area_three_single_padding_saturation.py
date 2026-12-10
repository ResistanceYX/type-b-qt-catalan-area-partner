#!/usr/bin/env python3
"""Round 214: exact singleton saturation of the 155 selected fibers at one padding.

The single-padding lift of every Round-213 area-three source is an area-four
path. The 147 triple-corner sources become four-corner paths and the eight
adjacent-(2,1) sources become separated (1,2,1) paths. The unique area-four
B-family collision is excluded by its first parameter. No target coefficients
or solver are used; m>=2 and the original area-partner problem remain open.
"""
from __future__ import annotations

import argparse
import collections
import hashlib
import json
import math
from pathlib import Path
import sys

from . import area_three_source_reverse_transport as previous
from . import area_four_descent_set_collisions as area_four

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "area-three-single-padding-saturation.json"
VerificationError = previous.VerificationError
require = previous.require
canonical_bytes = previous.canonical_bytes
path_record = previous.path_record
root_filter_partition = previous.root_filter_partition
path_from_partition = previous.path_from_partition
generalized_word = previous.generalized_word
generalized_partition = previous.generalized_partition
generalized_signature = previous.generalized_signature
decode_area_four_signature = area_four.decode_area_four_signature


def area_three_record(n: int, family: str, parameters: tuple[int, ...], check: bool) -> dict:
    return previous.record_from_family(n, (family, parameters), check)


def area_four_record(n: int, reading: tuple[str, tuple[int, ...]], check: bool) -> dict:
    family, parameters = reading
    if family == "four_corners":
        return area_four.four_corner_record(n, parameters, check)
    if family == "two_one_one":
        return area_four.a_record(n, *parameters, check)
    if family == "one_two_one":
        return area_four.b_record(n, *parameters, check)
    require(family == "terminal_three_one" and not parameters, reading)
    return area_four.terminal_record(n, check)


# ROUND214_SHARED_BODY_START
# (source key, area-three family, parameters, base signature, base word).
BASE_INPUT = (('ts001',
  'adjacent_two_one',
  (11,),
  (1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 25),
  'NENENENENENENENENENENENNNE'),
 ('ts002',
  'triple_corner',
  (10, 11, 12),
  (1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 22, 24),
  'NENENENENENENENENENENNENEN'),
 ('ts003', 'adjacent_two_one', (10,), (1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 23), 'NENENENENENENENENENENNNEEE'),
 ('ts004',
  'triple_corner',
  (9, 10, 12),
  (1, 3, 5, 7, 9, 11, 13, 15, 17, 20, 22),
  'NENENENENENENENENENNENEENN'),
 ('ts005',
  'triple_corner',
  (9, 10, 11),
  (1, 3, 5, 7, 9, 11, 13, 15, 17, 20, 22, 24),
  'NENENENENENENENENENNENENEE'),
 ('ts006',
  'triple_corner',
  (9, 11, 12),
  (1, 3, 5, 7, 9, 11, 13, 15, 17, 20, 24),
  'NENENENENENENENENENNEENNEN'),
 ('ts007',
  'triple_corner',
  (8, 9, 10),
  (1, 3, 5, 7, 9, 11, 13, 15, 18, 20, 22, 25),
  'NENENENENENENENENNENENEENE'),
 ('ts008',
  'triple_corner',
  (8, 9, 12),
  (1, 3, 5, 7, 9, 11, 13, 15, 18, 20, 23),
  'NENENENENENENENENNENEENENN'),
 ('ts009',
  'triple_corner',
  (8, 9, 11),
  (1, 3, 5, 7, 9, 11, 13, 15, 18, 20, 24),
  'NENENENENENENENENNENEENNEE'),
 ('ts010',
  'triple_corner',
  (8, 11, 12),
  (1, 3, 5, 7, 9, 11, 13, 15, 18, 21, 24),
  'NENENENENENENENENNEENENNEN'),
 ('ts011', 'triple_corner', (8, 10, 12), (1, 3, 5, 7, 9, 11, 13, 15, 18, 22), 'NENENENENENENENENNEENNEENN'),
 ('ts012',
  'triple_corner',
  (8, 10, 11),
  (1, 3, 5, 7, 9, 11, 13, 15, 18, 22, 24),
  'NENENENENENENENENNEENNENEE'),
 ('ts013', 'adjacent_two_one', (8,), (1, 3, 5, 7, 9, 11, 13, 15, 19, 23, 25), 'NENENENENENENENENNNEEENENE'),
 ('ts014',
  'triple_corner',
  (7, 8, 9),
  (1, 3, 5, 7, 9, 11, 13, 16, 18, 20, 23, 25),
  'NENENENENENENENNENENEENENE'),
 ('ts015',
  'triple_corner',
  (7, 8, 12),
  (1, 3, 5, 7, 9, 11, 13, 16, 18, 21, 23),
  'NENENENENENENENNENEENENENN'),
 ('ts016',
  'triple_corner',
  (7, 8, 11),
  (1, 3, 5, 7, 9, 11, 13, 16, 18, 21, 24),
  'NENENENENENENENNENEENENNEE'),
 ('ts017',
  'triple_corner',
  (7, 8, 10),
  (1, 3, 5, 7, 9, 11, 13, 16, 18, 22, 25),
  'NENENENENENENENNENEENNEENE'),
 ('ts018',
  'triple_corner',
  (7, 11, 12),
  (1, 3, 5, 7, 9, 11, 13, 16, 19, 21, 24),
  'NENENENENENENENNEENENENNEN'),
 ('ts019', 'triple_corner', (7, 10, 12), (1, 3, 5, 7, 9, 11, 13, 16, 19, 22), 'NENENENENENENENNEENENNEENN'),
 ('ts020',
  'triple_corner',
  (7, 10, 11),
  (1, 3, 5, 7, 9, 11, 13, 16, 19, 22, 24),
  'NENENENENENENENNEENENNENEE'),
 ('ts021',
  'triple_corner',
  (7, 9, 10),
  (1, 3, 5, 7, 9, 11, 13, 16, 20, 22, 25),
  'NENENENENENENENNEENNENEENE'),
 ('ts022', 'triple_corner', (7, 9, 12), (1, 3, 5, 7, 9, 11, 13, 16, 20, 23), 'NENENENENENENENNEENNEENENN'),
 ('ts023', 'triple_corner', (7, 9, 11), (1, 3, 5, 7, 9, 11, 13, 16, 20, 24), 'NENENENENENENENNEENNEENNEE'),
 ('ts024', 'adjacent_two_one', (7,), (1, 3, 5, 7, 9, 11, 13, 17, 21, 23, 25), 'NENENENENENENENNNEEENENENE'),
 ('ts025',
  'triple_corner',
  (6, 7, 8),
  (1, 3, 5, 7, 9, 11, 14, 16, 18, 21, 23, 25),
  'NENENENENENENNENENEENENENE'),
 ('ts026',
  'triple_corner',
  (6, 7, 12),
  (1, 3, 5, 7, 9, 11, 14, 16, 19, 21, 23),
  'NENENENENENENNENEENENENENN'),
 ('ts027',
  'triple_corner',
  (6, 7, 11),
  (1, 3, 5, 7, 9, 11, 14, 16, 19, 21, 24),
  'NENENENENENENNENEENENENNEE'),
 ('ts028',
  'triple_corner',
  (6, 7, 10),
  (1, 3, 5, 7, 9, 11, 14, 16, 19, 22, 25),
  'NENENENENENENNENEENENNEENE'),
 ('ts029', 'triple_corner', (6, 7, 9), (1, 3, 5, 7, 9, 11, 14, 16, 20, 23, 25), 'NENENENENENENNENEENNEENENE'),
 ('ts030',
  'triple_corner',
  (6, 11, 12),
  (1, 3, 5, 7, 9, 11, 14, 17, 19, 21, 24),
  'NENENENENENENNEENENENENNEN'),
 ('ts031', 'triple_corner', (6, 10, 12), (1, 3, 5, 7, 9, 11, 14, 17, 19, 22), 'NENENENENENENNEENENENNEENN'),
 ('ts032',
  'triple_corner',
  (6, 10, 11),
  (1, 3, 5, 7, 9, 11, 14, 17, 19, 22, 24),
  'NENENENENENENNEENENENNENEE'),
 ('ts033',
  'triple_corner',
  (6, 9, 10),
  (1, 3, 5, 7, 9, 11, 14, 17, 20, 22, 25),
  'NENENENENENENNEENENNENEENE'),
 ('ts034', 'triple_corner', (6, 9, 12), (1, 3, 5, 7, 9, 11, 14, 17, 20, 23), 'NENENENENENENNEENENNEENENN'),
 ('ts035', 'triple_corner', (6, 9, 11), (1, 3, 5, 7, 9, 11, 14, 17, 20, 24), 'NENENENENENENNEENENNEENNEE'),
 ('ts036', 'triple_corner', (6, 8, 9), (1, 3, 5, 7, 9, 11, 14, 18, 20, 23, 25), 'NENENENENENENNEENNENEENENE'),
 ('ts037', 'triple_corner', (6, 8, 12), (1, 3, 5, 7, 9, 11, 14, 18, 21, 23), 'NENENENENENENNEENNEENENENN'),
 ('ts038', 'triple_corner', (6, 8, 11), (1, 3, 5, 7, 9, 11, 14, 18, 21, 24), 'NENENENENENENNEENNEENENNEE'),
 ('ts039', 'triple_corner', (6, 8, 10), (1, 3, 5, 7, 9, 11, 14, 18, 22, 25), 'NENENENENENENNEENNEENNEENE'),
 ('ts040', 'adjacent_two_one', (6,), (1, 3, 5, 7, 9, 11, 15, 19, 21, 23, 25), 'NENENENENENENNNEEENENENENE'),
 ('ts041',
  'triple_corner',
  (5, 6, 7),
  (1, 3, 5, 7, 9, 12, 14, 16, 19, 21, 23, 25),
  'NENENENENENNENENEENENENENE'),
 ('ts042',
  'triple_corner',
  (5, 6, 12),
  (1, 3, 5, 7, 9, 12, 14, 17, 19, 21, 23),
  'NENENENENENNENEENENENENENN'),
 ('ts043',
  'triple_corner',
  (5, 6, 11),
  (1, 3, 5, 7, 9, 12, 14, 17, 19, 21, 24),
  'NENENENENENNENEENENENENNEE'),
 ('ts044',
  'triple_corner',
  (5, 6, 10),
  (1, 3, 5, 7, 9, 12, 14, 17, 19, 22, 25),
  'NENENENENENNENEENENENNEENE'),
 ('ts045', 'triple_corner', (5, 6, 9), (1, 3, 5, 7, 9, 12, 14, 17, 20, 23, 25), 'NENENENENENNENEENENNEENENE'),
 ('ts046', 'triple_corner', (5, 6, 8), (1, 3, 5, 7, 9, 12, 14, 18, 21, 23, 25), 'NENENENENENNENEENNEENENENE'),
 ('ts047',
  'triple_corner',
  (5, 11, 12),
  (1, 3, 5, 7, 9, 12, 15, 17, 19, 21, 24),
  'NENENENENENNEENENENENENNEN'),
 ('ts048', 'triple_corner', (5, 10, 12), (1, 3, 5, 7, 9, 12, 15, 17, 19, 22), 'NENENENENENNEENENENENNEENN'),
 ('ts049',
  'triple_corner',
  (5, 10, 11),
  (1, 3, 5, 7, 9, 12, 15, 17, 19, 22, 24),
  'NENENENENENNEENENENENNENEE'),
 ('ts050',
  'triple_corner',
  (5, 9, 10),
  (1, 3, 5, 7, 9, 12, 15, 17, 20, 22, 25),
  'NENENENENENNEENENENNENEENE'),
 ('ts051', 'triple_corner', (5, 9, 12), (1, 3, 5, 7, 9, 12, 15, 17, 20, 23), 'NENENENENENNEENENENNEENENN'),
 ('ts052', 'triple_corner', (5, 9, 11), (1, 3, 5, 7, 9, 12, 15, 17, 20, 24), 'NENENENENENNEENENENNEENNEE'),
 ('ts053', 'triple_corner', (5, 8, 9), (1, 3, 5, 7, 9, 12, 15, 18, 20, 23, 25), 'NENENENENENNEENENNENEENENE'),
 ('ts054', 'triple_corner', (5, 8, 12), (1, 3, 5, 7, 9, 12, 15, 18, 21, 23), 'NENENENENENNEENENNEENENENN'),
 ('ts055', 'triple_corner', (5, 8, 11), (1, 3, 5, 7, 9, 12, 15, 18, 21, 24), 'NENENENENENNEENENNEENENNEE'),
 ('ts056', 'triple_corner', (5, 8, 10), (1, 3, 5, 7, 9, 12, 15, 18, 22, 25), 'NENENENENENNEENENNEENNEENE'),
 ('ts057', 'triple_corner', (5, 7, 8), (1, 3, 5, 7, 9, 12, 16, 18, 21, 23, 25), 'NENENENENENNEENNENEENENENE'),
 ('ts058', 'triple_corner', (5, 7, 12), (1, 3, 5, 7, 9, 12, 16, 19, 21, 23), 'NENENENENENNEENNEENENENENN'),
 ('ts059', 'triple_corner', (5, 7, 11), (1, 3, 5, 7, 9, 12, 16, 19, 21, 24), 'NENENENENENNEENNEENENENNEE'),
 ('ts060', 'triple_corner', (5, 7, 10), (1, 3, 5, 7, 9, 12, 16, 19, 22, 25), 'NENENENENENNEENNEENENNEENE'),
 ('ts061', 'triple_corner', (5, 7, 9), (1, 3, 5, 7, 9, 12, 16, 20, 23, 25), 'NENENENENENNEENNEENNEENENE'),
 ('ts062', 'adjacent_two_one', (5,), (1, 3, 5, 7, 9, 13, 17, 19, 21, 23, 25), 'NENENENENENNNEEENENENENENE'),
 ('ts063',
  'triple_corner',
  (4, 5, 12),
  (1, 3, 5, 7, 10, 12, 15, 17, 19, 21, 23),
  'NENENENENNENEENENENENENENN'),
 ('ts064',
  'triple_corner',
  (4, 5, 9),
  (1, 3, 5, 7, 10, 12, 15, 17, 20, 23, 25),
  'NENENENENNENEENENENNEENENE'),
 ('ts065',
  'triple_corner',
  (4, 5, 8),
  (1, 3, 5, 7, 10, 12, 15, 18, 21, 23, 25),
  'NENENENENNENEENENNEENENENE'),
 ('ts066',
  'triple_corner',
  (4, 11, 12),
  (1, 3, 5, 7, 10, 13, 15, 17, 19, 21, 24),
  'NENENENENNEENENENENENENNEN'),
 ('ts067', 'triple_corner', (4, 10, 12), (1, 3, 5, 7, 10, 13, 15, 17, 19, 22), 'NENENENENNEENENENENENNEENN'),
 ('ts068',
  'triple_corner',
  (4, 10, 11),
  (1, 3, 5, 7, 10, 13, 15, 17, 19, 22, 24),
  'NENENENENNEENENENENENNENEE'),
 ('ts069',
  'triple_corner',
  (4, 9, 10),
  (1, 3, 5, 7, 10, 13, 15, 17, 20, 22, 25),
  'NENENENENNEENENENENNENEENE'),
 ('ts070', 'triple_corner', (4, 9, 12), (1, 3, 5, 7, 10, 13, 15, 17, 20, 23), 'NENENENENNEENENENENNEENENN'),
 ('ts071', 'triple_corner', (4, 9, 11), (1, 3, 5, 7, 10, 13, 15, 17, 20, 24), 'NENENENENNEENENENENNEENNEE'),
 ('ts072',
  'triple_corner',
  (4, 8, 9),
  (1, 3, 5, 7, 10, 13, 15, 18, 20, 23, 25),
  'NENENENENNEENENENNENEENENE'),
 ('ts073', 'triple_corner', (4, 8, 12), (1, 3, 5, 7, 10, 13, 15, 18, 21, 23), 'NENENENENNEENENENNEENENENN'),
 ('ts074', 'triple_corner', (4, 8, 11), (1, 3, 5, 7, 10, 13, 15, 18, 21, 24), 'NENENENENNEENENENNEENENNEE'),
 ('ts075', 'triple_corner', (4, 8, 10), (1, 3, 5, 7, 10, 13, 15, 18, 22, 25), 'NENENENENNEENENENNEENNEENE'),
 ('ts076',
  'triple_corner',
  (4, 7, 8),
  (1, 3, 5, 7, 10, 13, 16, 18, 21, 23, 25),
  'NENENENENNEENENNENEENENENE'),
 ('ts077', 'triple_corner', (4, 7, 12), (1, 3, 5, 7, 10, 13, 16, 19, 21, 23), 'NENENENENNEENENNEENENENENN'),
 ('ts078', 'triple_corner', (4, 7, 11), (1, 3, 5, 7, 10, 13, 16, 19, 21, 24), 'NENENENENNEENENNEENENENNEE'),
 ('ts079', 'triple_corner', (4, 7, 10), (1, 3, 5, 7, 10, 13, 16, 19, 22, 25), 'NENENENENNEENENNEENENNEENE'),
 ('ts080', 'triple_corner', (4, 7, 9), (1, 3, 5, 7, 10, 13, 16, 20, 23, 25), 'NENENENENNEENENNEENNEENENE'),
 ('ts081', 'adjacent_two_one', (4,), (1, 3, 5, 7, 11, 15, 17, 19, 21, 23, 25), 'NENENENENNNEEENENENENENENE'),
 ('ts082',
  'triple_corner',
  (3, 4, 5),
  (1, 3, 5, 8, 10, 12, 15, 17, 19, 21, 23, 25),
  'NENENENNENENEENENENENENENE'),
 ('ts083',
  'triple_corner',
  (3, 4, 12),
  (1, 3, 5, 8, 10, 13, 15, 17, 19, 21, 23),
  'NENENENNENEENENENENENENENN'),
 ('ts084',
  'triple_corner',
  (3, 4, 11),
  (1, 3, 5, 8, 10, 13, 15, 17, 19, 21, 24),
  'NENENENNENEENENENENENENNEE'),
 ('ts085',
  'triple_corner',
  (3, 4, 10),
  (1, 3, 5, 8, 10, 13, 15, 17, 19, 22, 25),
  'NENENENNENEENENENENENNEENE'),
 ('ts086',
  'triple_corner',
  (3, 4, 9),
  (1, 3, 5, 8, 10, 13, 15, 17, 20, 23, 25),
  'NENENENNENEENENENENNEENENE'),
 ('ts087',
  'triple_corner',
  (3, 4, 8),
  (1, 3, 5, 8, 10, 13, 15, 18, 21, 23, 25),
  'NENENENNENEENENENNEENENENE'),
 ('ts088',
  'triple_corner',
  (3, 4, 7),
  (1, 3, 5, 8, 10, 13, 16, 19, 21, 23, 25),
  'NENENENNENEENENNEENENENENE'),
 ('ts089',
  'triple_corner',
  (3, 11, 12),
  (1, 3, 5, 8, 11, 13, 15, 17, 19, 21, 24),
  'NENENENNEENENENENENENENNEN'),
 ('ts090', 'triple_corner', (3, 10, 12), (1, 3, 5, 8, 11, 13, 15, 17, 19, 22), 'NENENENNEENENENENENENNEENN'),
 ('ts091',
  'triple_corner',
  (3, 10, 11),
  (1, 3, 5, 8, 11, 13, 15, 17, 19, 22, 24),
  'NENENENNEENENENENENENNENEE'),
 ('ts092',
  'triple_corner',
  (3, 9, 10),
  (1, 3, 5, 8, 11, 13, 15, 17, 20, 22, 25),
  'NENENENNEENENENENENNENEENE'),
 ('ts093', 'triple_corner', (3, 9, 12), (1, 3, 5, 8, 11, 13, 15, 17, 20, 23), 'NENENENNEENENENENENNEENENN'),
 ('ts094', 'triple_corner', (3, 9, 11), (1, 3, 5, 8, 11, 13, 15, 17, 20, 24), 'NENENENNEENENENENENNEENNEE'),
 ('ts095',
  'triple_corner',
  (3, 8, 9),
  (1, 3, 5, 8, 11, 13, 15, 18, 20, 23, 25),
  'NENENENNEENENENENNENEENENE'),
 ('ts096', 'triple_corner', (3, 8, 12), (1, 3, 5, 8, 11, 13, 15, 18, 21, 23), 'NENENENNEENENENENNEENENENN'),
 ('ts097', 'triple_corner', (3, 8, 11), (1, 3, 5, 8, 11, 13, 15, 18, 21, 24), 'NENENENNEENENENENNEENENNEE'),
 ('ts098', 'triple_corner', (3, 8, 10), (1, 3, 5, 8, 11, 13, 15, 18, 22, 25), 'NENENENNEENENENENNEENNEENE'),
 ('ts099',
  'triple_corner',
  (3, 7, 8),
  (1, 3, 5, 8, 11, 13, 16, 18, 21, 23, 25),
  'NENENENNEENENENNENEENENENE'),
 ('ts100', 'triple_corner', (3, 7, 12), (1, 3, 5, 8, 11, 13, 16, 19, 21, 23), 'NENENENNEENENENNEENENENENN'),
 ('ts101', 'triple_corner', (3, 7, 11), (1, 3, 5, 8, 11, 13, 16, 19, 21, 24), 'NENENENNEENENENNEENENENNEE'),
 ('ts102', 'triple_corner', (3, 7, 10), (1, 3, 5, 8, 11, 13, 16, 19, 22, 25), 'NENENENNEENENENNEENENNEENE'),
 ('ts103', 'triple_corner', (3, 7, 9), (1, 3, 5, 8, 11, 13, 16, 20, 23, 25), 'NENENENNEENENENNEENNEENENE'),
 ('ts104',
  'triple_corner',
  (3, 6, 7),
  (1, 3, 5, 8, 11, 14, 16, 19, 21, 23, 25),
  'NENENENNEENENNENEENENENENE'),
 ('ts105', 'triple_corner', (3, 6, 12), (1, 3, 5, 8, 11, 14, 17, 19, 21, 23), 'NENENENNEENENNEENENENENENN'),
 ('ts106', 'triple_corner', (3, 6, 9), (1, 3, 5, 8, 11, 14, 17, 20, 23, 25), 'NENENENNEENENNEENENNEENENE'),
 ('ts107', 'triple_corner', (3, 6, 8), (1, 3, 5, 8, 11, 14, 18, 21, 23, 25), 'NENENENNEENENNEENNEENENENE'),
 ('ts108', 'triple_corner', (3, 5, 12), (1, 3, 5, 8, 12, 15, 17, 19, 21, 23), 'NENENENNEENNEENENENENENENN'),
 ('ts109', 'triple_corner', (3, 5, 9), (1, 3, 5, 8, 12, 15, 17, 20, 23, 25), 'NENENENNEENNEENENENNEENENE'),
 ('ts110', 'triple_corner', (3, 5, 8), (1, 3, 5, 8, 12, 15, 18, 21, 23, 25), 'NENENENNEENNEENENNEENENENE'),
 ('ts111', 'adjacent_two_one', (3,), (1, 3, 5, 9, 13, 15, 17, 19, 21, 23, 25), 'NENENENNNEEENENENENENENENE'),
 ('ts112',
  'triple_corner',
  (2, 3, 4),
  (1, 3, 6, 8, 10, 13, 15, 17, 19, 21, 23, 25),
  'NENENNENENEENENENENENENENE'),
 ('ts113',
  'triple_corner',
  (2, 3, 12),
  (1, 3, 6, 8, 11, 13, 15, 17, 19, 21, 23),
  'NENENNENEENENENENENENENENN'),
 ('ts114',
  'triple_corner',
  (2, 3, 11),
  (1, 3, 6, 8, 11, 13, 15, 17, 19, 21, 24),
  'NENENNENEENENENENENENENNEE'),
 ('ts115',
  'triple_corner',
  (2, 3, 10),
  (1, 3, 6, 8, 11, 13, 15, 17, 19, 22, 25),
  'NENENNENEENENENENENENNEENE'),
 ('ts116',
  'triple_corner',
  (2, 3, 9),
  (1, 3, 6, 8, 11, 13, 15, 17, 20, 23, 25),
  'NENENNENEENENENENENNEENENE'),
 ('ts117',
  'triple_corner',
  (2, 3, 8),
  (1, 3, 6, 8, 11, 13, 15, 18, 21, 23, 25),
  'NENENNENEENENENENNEENENENE'),
 ('ts118',
  'triple_corner',
  (2, 3, 7),
  (1, 3, 6, 8, 11, 13, 16, 19, 21, 23, 25),
  'NENENNENEENENENNEENENENENE'),
 ('ts119',
  'triple_corner',
  (2, 3, 6),
  (1, 3, 6, 8, 11, 14, 17, 19, 21, 23, 25),
  'NENENNENEENENNEENENENENENE'),
 ('ts120',
  'triple_corner',
  (2, 3, 5),
  (1, 3, 6, 8, 12, 15, 17, 19, 21, 23, 25),
  'NENENNENEENNEENENENENENENE'),
 ('ts121',
  'triple_corner',
  (2, 11, 12),
  (1, 3, 6, 9, 11, 13, 15, 17, 19, 21, 24),
  'NENENNEENENENENENENENENNEN'),
 ('ts122', 'triple_corner', (2, 10, 12), (1, 3, 6, 9, 11, 13, 15, 17, 19, 22), 'NENENNEENENENENENENENNEENN'),
 ('ts123',
  'triple_corner',
  (2, 10, 11),
  (1, 3, 6, 9, 11, 13, 15, 17, 19, 22, 24),
  'NENENNEENENENENENENENNENEE'),
 ('ts124',
  'triple_corner',
  (2, 9, 10),
  (1, 3, 6, 9, 11, 13, 15, 17, 20, 22, 25),
  'NENENNEENENENENENENNENEENE'),
 ('ts125', 'triple_corner', (2, 9, 12), (1, 3, 6, 9, 11, 13, 15, 17, 20, 23), 'NENENNEENENENENENENNEENENN'),
 ('ts126', 'triple_corner', (2, 9, 11), (1, 3, 6, 9, 11, 13, 15, 17, 20, 24), 'NENENNEENENENENENENNEENNEE'),
 ('ts127',
  'triple_corner',
  (2, 8, 9),
  (1, 3, 6, 9, 11, 13, 15, 18, 20, 23, 25),
  'NENENNEENENENENENNENEENENE'),
 ('ts128', 'triple_corner', (2, 8, 12), (1, 3, 6, 9, 11, 13, 15, 18, 21, 23), 'NENENNEENENENENENNEENENENN'),
 ('ts129', 'triple_corner', (2, 8, 11), (1, 3, 6, 9, 11, 13, 15, 18, 21, 24), 'NENENNEENENENENENNEENENNEE'),
 ('ts130', 'triple_corner', (2, 8, 10), (1, 3, 6, 9, 11, 13, 15, 18, 22, 25), 'NENENNEENENENENENNEENNEENE'),
 ('ts131',
  'triple_corner',
  (2, 7, 8),
  (1, 3, 6, 9, 11, 13, 16, 18, 21, 23, 25),
  'NENENNEENENENENNENEENENENE'),
 ('ts132', 'triple_corner', (2, 7, 12), (1, 3, 6, 9, 11, 13, 16, 19, 21, 23), 'NENENNEENENENENNEENENENENN'),
 ('ts133', 'triple_corner', (2, 7, 11), (1, 3, 6, 9, 11, 13, 16, 19, 21, 24), 'NENENNEENENENENNEENENENNEE'),
 ('ts134', 'triple_corner', (2, 7, 10), (1, 3, 6, 9, 11, 13, 16, 19, 22, 25), 'NENENNEENENENENNEENENNEENE'),
 ('ts135', 'triple_corner', (2, 7, 9), (1, 3, 6, 9, 11, 13, 16, 20, 23, 25), 'NENENNEENENENENNEENNEENENE'),
 ('ts136',
  'triple_corner',
  (2, 6, 7),
  (1, 3, 6, 9, 11, 14, 16, 19, 21, 23, 25),
  'NENENNEENENENNENEENENENENE'),
 ('ts137', 'triple_corner', (2, 6, 12), (1, 3, 6, 9, 11, 14, 17, 19, 21, 23), 'NENENNEENENENNEENENENENENN'),
 ('ts138', 'triple_corner', (2, 6, 11), (1, 3, 6, 9, 11, 14, 17, 19, 21, 24), 'NENENNEENENENNEENENENENNEE'),
 ('ts139', 'triple_corner', (2, 6, 10), (1, 3, 6, 9, 11, 14, 17, 19, 22, 25), 'NENENNEENENENNEENENENNEENE'),
 ('ts140', 'triple_corner', (2, 6, 9), (1, 3, 6, 9, 11, 14, 17, 20, 23, 25), 'NENENNEENENENNEENENNEENENE'),
 ('ts141', 'triple_corner', (2, 6, 8), (1, 3, 6, 9, 11, 14, 18, 21, 23, 25), 'NENENNEENENENNEENNEENENENE'),
 ('ts142',
  'triple_corner',
  (2, 5, 6),
  (1, 3, 6, 9, 12, 14, 17, 19, 21, 23, 25),
  'NENENNEENENNENEENENENENENE'),
 ('ts143', 'triple_corner', (2, 5, 12), (1, 3, 6, 9, 12, 15, 17, 19, 21, 23), 'NENENNEENENNEENENENENENENN'),
 ('ts144', 'triple_corner', (2, 5, 11), (1, 3, 6, 9, 12, 15, 17, 19, 21, 24), 'NENENNEENENNEENENENENENNEE'),
 ('ts145', 'triple_corner', (2, 5, 10), (1, 3, 6, 9, 12, 15, 17, 19, 22, 25), 'NENENNEENENNEENENENENNEENE'),
 ('ts146', 'triple_corner', (2, 5, 9), (1, 3, 6, 9, 12, 15, 17, 20, 23, 25), 'NENENNEENENNEENENENNEENENE'),
 ('ts147', 'triple_corner', (2, 5, 8), (1, 3, 6, 9, 12, 15, 18, 21, 23, 25), 'NENENNEENENNEENENNEENENENE'),
 ('ts148', 'triple_corner', (2, 5, 7), (1, 3, 6, 9, 12, 16, 19, 21, 23, 25), 'NENENNEENENNEENNEENENENENE'),
 ('ts149',
  'triple_corner',
  (2, 4, 5),
  (1, 3, 6, 10, 12, 15, 17, 19, 21, 23, 25),
  'NENENNEENNENEENENENENENENE'),
 ('ts150', 'triple_corner', (2, 4, 12), (1, 3, 6, 10, 13, 15, 17, 19, 21, 23), 'NENENNEENNEENENENENENENENN'),
 ('ts151', 'triple_corner', (2, 4, 11), (1, 3, 6, 10, 13, 15, 17, 19, 21, 24), 'NENENNEENNEENENENENENENNEE'),
 ('ts152', 'triple_corner', (2, 4, 10), (1, 3, 6, 10, 13, 15, 17, 19, 22, 25), 'NENENNEENNEENENENENENNEENE'),
 ('ts153', 'triple_corner', (2, 4, 9), (1, 3, 6, 10, 13, 15, 17, 20, 23, 25), 'NENENNEENNEENENENENNEENENE'),
 ('ts154', 'triple_corner', (2, 4, 8), (1, 3, 6, 10, 13, 15, 18, 21, 23, 25), 'NENENNEENNEENENENNEENENENE'),
 ('ts155', 'triple_corner', (2, 4, 7), (1, 3, 6, 10, 13, 16, 19, 21, 23, 25), 'NENENNEENNEENENNEENENENENE'))

FULL_REPLAY_ORDERS = tuple(range(15, 21))
HIGH_ORDER_REPLAY_ORDERS = (50, 100, 1000)
EXPECTED_BASE_FAMILY_COUNTS = {"triple_corner": 147, "adjacent_two_one": 8}
EXPECTED_LIFTED_FAMILY_COUNTS = {"four_corners": 147, "one_two_one": 8}


def safe_binomial(n: int, r: int) -> int:
    return math.comb(n, r) if 0 <= r <= n else 0


def single_padding_rows(n: int) -> tuple[int, ...]:
    require(type(n) is int and n >= 1, n)
    return tuple(range(max(0, n - 14)))


def single_padding_cell_count(n: int) -> int:
    return len(single_padding_rows(n))


def mapped_reading(n: int, r: int, family: str,
                   parameters: tuple[int, ...]) -> tuple[str, tuple[int, ...]]:
    require(type(n) is int and n >= 15 and type(r) is int and r in single_padding_rows(n), (n, r))
    k = n - 13
    if family == "triple_corner":
        require(len(parameters) == 3, parameters)
        i, j, h = parameters
        require(0 <= i < j < h < 13, parameters)
        rows = (r, k + i, k + j, k + h)
        require(0 <= rows[0] < rows[1] < rows[2] < rows[3] < n, (n, r, rows))
        return "four_corners", rows
    require(family == "adjacent_two_one" and len(parameters) == 1, (family, parameters))
    i = parameters[0]
    require(0 <= i <= 11, i)
    reading = ("one_two_one", (r, k + i))
    require(0 <= r < k + i <= n - 2, (n, r, reading))
    # The only area-four collision has first B parameter n-5, impossible here.
    require(r <= n - 15 < n - 5, (n, r))
    return reading


def base_census() -> dict:
    rows = []
    counts = collections.Counter()
    for code, family, parameters, signature, word in BASE_INPUT:
        record = area_three_record(13, family, parameters, True)
        require(record["word"] == word and record["area"] == 3 and
                tuple(record["descent_positions"]) == signature and
                record["strict_inverse_checked"], (code, record))
        counts[family] += 1
        rows.append({"source_key_code": code, "base_family": family,
                     "base_parameters": list(parameters), "base_descent_positions": list(signature),
                     "base_word": word, "base_area": 3, "base_fiber_size": 1})
    require(len(rows) == 155 and dict(counts) == EXPECTED_BASE_FAMILY_COUNTS, counts)
    require(len({row["source_key_code"] for row in rows}) == 155 and
            len({row["base_word"] for row in rows}) == 155 and
            len({tuple(row["base_descent_positions"]) for row in rows}) == 155, rows)
    require([row["source_key_code"] for row in rows] ==
            [f"ts{index:03d}" for index in range(1, 156)], rows)
    return {"order": 13, "source_key_count": 155, "source_path_count": 155,
            "source_family_counts": dict(counts), "fixed_literal_input_used": True,
            "complete_area_three_decoder_checked": True, "source_keys": rows}


def symbolic_certificates() -> list[dict]:
    rows = []
    for code, family, parameters, _signature, _word in BASE_INPUT:
        if family == "triple_corner":
            rows.append({"source_key_code": code, "base_family": family,
                         "base_parameters": list(parameters),
                         "lifted_family": "four_corners",
                         "lifted_parameter_formula": "(r,k+i,k+j,k+h)",
                         "single_padding_count": 1,
                         "collision_exclusion": "Q is injective and cross-family separated by Theorem 199.7",
                         "unique_B_00101_collision_possible": False,
                         "exact_singleton_at_every_order": True})
        else:
            rows.append({"source_key_code": code, "base_family": family,
                         "base_parameters": list(parameters),
                         "lifted_family": "one_two_one",
                         "lifted_parameter_formula": "(r,k+i)",
                         "single_padding_count": 1,
                         "collision_exclusion": "the unique B collision needs r=n-5, but r<=n-15",
                         "unique_B_00101_collision_possible": False,
                         "exact_singleton_at_every_order": True})
    require(len(rows) == 155 and
            sum(row["lifted_family"] == "four_corners" for row in rows) == 147 and
            sum(row["lifted_family"] == "one_two_one" for row in rows) == 8, rows)
    return rows


def unit_replay(n: int, r: int, check_strict_inverse: bool) -> dict:
    require(type(check_strict_inverse) is bool, check_strict_inverse)
    k = n - 13
    F = (r,)
    certificates = []
    family_counts = collections.Counter()
    for code, base_family, parameters, base_signature, base_word in BASE_INPUT:
        reading = mapped_reading(n, r, base_family, parameters)
        mapped = area_four_record(n, reading, check_strict_inverse)
        constructed = generalized_word(n, base_word, F)
        base_record = area_three_record(13, base_family, parameters, False)
        partition = generalized_partition(n, tuple(base_record["strict_partition"]), F)
        signature = generalized_signature(k, base_signature, F)
        actual = path_record(constructed)
        require(mapped["word"] == constructed and mapped["area"] == actual["area"] == 4 and
                tuple(mapped["descent_positions"]) == tuple(actual["descent_positions"]) == signature and
                tuple(mapped["strict_partition"]) == partition, (n, r, code, reading))
        require(decode_area_four_signature(n, list(signature)) == [reading], (n, r, code, reading))
        if check_strict_inverse:
            require(root_filter_partition(n, constructed) == partition and
                    path_from_partition(n, partition) == constructed, (n, r, code))
        low_even = [position for position in signature if position % 2 == 0 and position <= 2 * k]
        require(low_even == [2 * r + 2], (n, r, code, low_even))
        family, lifted_parameters = reading
        require(not (family == "one_two_one" and lifted_parameters[0] == n - 5), (n, r, code))
        family_counts[family] += 1
        certificates.append({"source_key_code": code, "base_family": base_family,
                             "base_parameters": list(parameters),
                             "lifted_family": family, "lifted_parameters": list(lifted_parameters),
                             "descent_positions": list(signature), "actual_words": [constructed],
                             "actual_global_fiber_size": 1, "actual_key_deficit": 0,
                             "is_actual_collision_key": False,
                             "additional_actual_source_words": [],
                             "additional_actual_source_word_count": 0,
                             "strict_inverse_checked": check_strict_inverse,
                             "complete_area_four_decoder_checked": True,
                             "exact_singleton_at_this_unit": True})
    require(dict(family_counts) == EXPECTED_LIFTED_FAMILY_COUNTS and
            len({tuple(row["descent_positions"]) for row in certificates}) == 155 and
            len({row["actual_words"][0] for row in certificates}) == 155, (n, r, family_counts))
    return {"order": n, "k": k, "padding_rows": [r], "padding_size": 1,
            "source_area": 4, "selected_source_key_count": 155,
            "selected_source_path_count": 155, "source_family_counts": dict(family_counts),
            "actual_collision_key_count": 0, "actual_key_deficit": 0,
            "additional_actual_source_word_count": 0,
            "all_155_fibers_exact_singletons": True,
            "all_strict_inverses_checked": check_strict_inverse,
            "unique_low_even_descent": 2 * r + 2,
            "inherited_ten_family_separation_from_round213": True,
            "fiber_certificates": certificates}


def finite_replays() -> list[dict]:
    rows = [unit_replay(n, r, True) for n in FULL_REPLAY_ORDERS for r in single_padding_rows(n)]
    require(len(rows) == 21 and sum(row["selected_source_key_count"] for row in rows) == 3255, len(rows))
    return rows


def high_order_replays() -> list[dict]:
    rows = []
    for n in HIGH_ORDER_REPLAY_ORDERS:
        legal = single_padding_rows(n)
        for r in sorted({0, legal[len(legal) // 2], legal[-1]}):
            rows.append(unit_replay(n, r, False))
    require(len(rows) == 9 and sum(row["selected_source_key_count"] for row in rows) == 1395, len(rows))
    return rows


def lower_bound_pair(n: int, area: int) -> tuple[int, int]:
    require(type(n) is int and n >= 1 and type(area) is int and area >= 1, (n, area))
    def term(base_area: int, minimum_order: int, top: int) -> int:
        return safe_binomial(top, area - base_area) if area >= base_area and n >= minimum_order else 0
    b = term(4, 2 * area - 3, n - area - 1)
    t = term(6, 2 * area - 3, n - area - 3)
    q = term(8, 2 * area - 6, n - area - 2)
    u = term(9, 2 * area - 7, n - area - 2)
    v = term(10, 2 * area - 7, n - area - 3)
    w = safe_binomial(n - area - 4, area - 9) if area >= 9 and n >= 2 * area - 5 else 0
    if area >= 10 and n >= 13:
        k, m = n - 13, area - 10
        d = k - m
        N = (m * safe_binomial(d - 1, m) + (m - 1) * safe_binomial(d - 1, m - 1) +
             (1 if k > 0 else 0) * safe_binomial(d, m))
    else:
        N = 0
    r = safe_binomial(n - area - 5, area - 8) if area >= 8 and n >= 2 * area - 3 else 0
    s = safe_binomial(n - area - 6, area - 7) if area >= 7 and n >= 2 * area - 1 else 0
    z210 = safe_binomial(n - area - 7, area - 6) if area >= 6 and n >= 2 * area + 1 else 0
    z211 = safe_binomial(n - area - 8, area - 5) if area >= 5 and n >= 2 * area + 3 else 0
    collision = b + t + q + u + 17 * v + 35 * w + 2 * N + 15 * r + 28 * s + 19 * z210 + 5 * z211
    deficit = b + 2 * t + 3 * q + 4 * u + 39 * v + 60 * w + 4 * N + 16 * r + 28 * s + 19 * z210 + 5 * z211
    return collision, deficit


def lower_bound_replays() -> list[dict]:
    rows = []
    for n in range(13, 22):
        for area in range(3, 14):
            collision, deficit = lower_bound_pair(n, area)
            z213 = safe_binomial(n - area - 10, area - 3) if area >= 3 and n >= 2 * area + 7 else 0
            if area == 4:
                require(z213 == single_padding_cell_count(n), (n, area, z213))
            rows.append({"order": n, "area": area,
                         "round213_collision_key_lower_bound": collision,
                         "round213_cardinality_weighted_deficit_lower_bound": deficit,
                         "round214_collision_key_increment": 0,
                         "round214_deficit_increment": 0,
                         "round214_collision_key_lower_bound": collision,
                         "round214_cardinality_weighted_deficit_lower_bound": deficit,
                         "round213_z": z213,
                         "single_padding_cell_count_at_area_four": single_padding_cell_count(n) if area == 4 else 0})
    require(len(rows) == 99, len(rows))
    examples = {(13, 3): (0, 0), (13, 4): (1, 1), (13, 5): (12, 12),
                (15, 6): (53, 54), (16, 6): (66, 67), (17, 7): (181, 188),
                (13, 9): (38, 70), (13, 10): (18, 43), (14, 10): (22, 54)}
    for (n, area), expected in examples.items():
        require(lower_bound_pair(n, area) == expected, (n, area, lower_bound_pair(n, area), expected))
    require(lower_bound_pair(13, 5) == (12, 12) and (12, 12) != (18, 18),
            "the exact 18/18 census remains separate from the 12/12 lower bound")
    return rows


def arbitrary_order_theorem() -> dict:
    return {
        "range": "n>=15, k=n-13, F={r}, 0<=r<=k-2=n-15; source area is four",
        "Q_lift": "each triple-corner (i,j,h) maps to four_corners(r,k+i,k+j,k+h)",
        "B_lift": "each adjacent-(2,1) parameter i maps to one_two_one(r,k+i)",
        "word_and_partition_identification": "both sides have the same strict loss partition; the strict root-filter bijection identifies their words",
        "complete_fiber_conclusion": "the complete area-four decoder returns only the mapped reading; all 155 selected fibers are exact singletons",
        "unique_collision_exclusion": "Theorem 199.7 requires B first parameter n-5; here it is r<=n-15, so 00101 cannot occur",
        "unit_and_cross_unit_separation": "each unit has 147 Q keys and eight B keys; the unique low even descent 2r+2 recovers r",
        "old_family_separation": "the keys are exactly the Round-213 m=1 core keys, so its ten-family symbolic separation applies unchanged",
        "lower_bound": "extra actual words, collision keys and key deficit are all zero in these selected fibers; the Round-213 lower bounds remain unchanged",
        "scope_boundary": "m>=2, other area-four fibers, target-fiber saturation, multi-row sources and the original area-partner problem are not classified"
    }


def metadata() -> dict:
    return {"round": 214, "section": 220, "date": "2026-12-09",
            "title": "面积三源纤维单填充饱和与零新增下界",
            "fixed_key": "K(D)=(area(D),Des(T(D)))",
            "independent_structure_source": "the arbitrary-order complete area-four Q/A/B/T decoder and its unique B 00101 collision criterion",
            "target_file_read": False, "saved_target_compared": False, "solver_used": False,
            "old_formal_witnesses_modified": False, "github_uploaded": False,
            "update_package_created": False, "next_round_started": False,
            "tentative_packaging_round": 220,
            "round213_witness_sha256": "80959e7f0f79c2231ff26681341693ed36621cd5f352903644db5987b41a9d00",
            "round193_witness_sha256": "5d6e63a8859535fc282c4791ef86839507ec107b4ae8154f2064bf462f341a46",
            "independent_replay_scope": "independent paths, area, descents, strict diagrams, area-three records and the full area-four decoder; old-family separation is inherited symbolically, not re-enumerated"}


def build_analysis() -> dict:
    base = base_census()
    certificates = symbolic_certificates()
    full = finite_replays()
    high = high_order_replays()
    bounds = lower_bound_replays()
    all_units = full + high
    return {"metadata": metadata(), "arbitrary_order_theorem": arbitrary_order_theorem(),
            "order_thirteen_fixed_base_census": base,
            "symbolic_single_padding_certificates": certificates,
            "full_strict_inverse_replays": full, "high_order_formula_replays": high,
            "unchanged_lower_bound_replays": bounds,
            "summary": {"legal_single_padding_unit_count_at_order_n": "max(0,n-14)",
                        "exact_keys_per_unit": 155, "exact_paths_per_unit": 155,
                        "Q_keys_per_unit": 147, "B_keys_per_unit": 8,
                        "additional_actual_words_per_unit": 0,
                        "actual_collision_keys_per_unit": 0, "actual_key_deficit_per_unit": 0,
                        "full_strict_inverse_unit_count": len(full),
                        "full_strict_inverse_fiber_count": 3255,
                        "high_order_unit_count": len(high), "high_order_fiber_count": 1395,
                        "total_replayed_unit_count": len(all_units),
                        "total_replayed_fiber_count": sum(row["selected_source_key_count"] for row in all_units),
                        "lower_bound_replay_count": len(bounds),
                        "new_collision_key_increment": 0, "new_deficit_increment": 0,
                        "lower_bound_formula_changed": False,
                        "single_padding_arbitrary_order_saturation_proved": True,
                        "all_positive_padding_saturation_claimed": False,
                        "m_at_least_two_classified": False,
                        "natural_area_partner_constructed": False,
                        "actual_individual_second_exponent_constructed": False,
                        "arbitrary_order_actual_saved_target_constructed": False,
                        "complete_target_decomposition_constructed": False,
                        "original_problem_solved": False}}
# ROUND214_SHARED_BODY_END


def validate_against_round213() -> None:
    graph = previous.base_reverse_graph()
    actual_rows = []
    for row in graph["source_keys"]:
        family, parameters = previous.decode_area_three_signature(13, row["descent_positions"])
        actual_rows.append((row["source_key_code"], family, tuple(parameters),
                            tuple(row["descent_positions"]), row["constructed_source_words"][0]))
    simplified = tuple((code, family, tuple(parameters), tuple(signature), word)
                       for code, family, parameters, signature, word in BASE_INPUT)
    require(tuple(actual_rows) == simplified, "Round-213 fixed source table mismatch")
    for n in range(13, 22):
        for area in range(3, 14):
            old = previous.improved_lower_bound(n, area)
            require(lower_bound_pair(n, area) ==
                    (old["improved_collision_key_lower_bound"],
                     old["improved_cardinality_weighted_deficit_lower_bound"]), (n, area))


def write_new(result: dict, path: Path = DEFAULT_WITNESS) -> None:
    require(not path.exists(), f"refusing to overwrite formal witness: {path}")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(canonical_bytes(result))


def verify_witness(path: Path = DEFAULT_WITNESS) -> dict:
    raw = path.read_bytes()
    result = json.loads(raw)
    require(raw == canonical_bytes(result), path)
    validate_against_round213()
    rebuilt = build_analysis()
    require(rebuilt == result and canonical_bytes(rebuilt) == raw, path)
    return {"round": result["metadata"]["round"], "bytes": len(raw),
            "sha256": hashlib.sha256(raw).hexdigest(), "verified": True}


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--write-new", action="store_true")
    arguments = parser.parse_args(argv)
    if arguments.verify:
        print(json.dumps(verify_witness(), ensure_ascii=False, sort_keys=True))
        return 0
    validate_against_round213()
    result = build_analysis()
    if arguments.write_new:
        write_new(result)
    else:
        sys.stdout.buffer.write(canonical_bytes(result))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
