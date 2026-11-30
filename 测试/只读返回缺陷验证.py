#!/usr/bin/env python3
"""Independent standard-library verifier for 见证/运输/return-defects.json.

No project module or target file is imported/read and no file is written.
JDT, word formulas, suffix returns, defect polynomials and digests are rebuilt.
Explicit exceptions keep every check active under ``python -O``.
"""

from __future__ import annotations

import argparse
import collections
import hashlib
import json
import math
from pathlib import Path


class VerificationError(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise VerificationError(message)


def validate(word):
    require(type(word) is str and bool(word) and set(word) <= {"N", "E"}, word)
    height = 0
    for step in word:
        height += 1 if step == "N" else -1
        require(height >= 0, word)
    return word


def paths(n):
    require(type(n) is int and n >= 1, n)
    result = []

    def visit(word, height):
        if len(word) == 2 * n:
            result.append(word)
            return
        visit(word + "N", height + 1)
        if height:
            visit(word + "E", height - 1)

    visit("", 0)
    require(len(result) == math.comb(2 * n, n), n)
    return result


def area(word):
    validate(word)
    require(len(word) % 2 == 0, word)
    n = len(word) // 2
    x = y = value = 0
    for step in word:
        if step == "N":
            value += (y if y < n else 2 * n - y) - x
            y += 1
        else:
            x += 1
    return value


def inversion(word):
    validate(word)
    north = value = 0
    for step in word:
        if step == "N":
            north += 1
        else:
            value += north
    return value


def first_return(word):
    validate(word)
    height = 0
    for position, step in enumerate(word, 1):
        height += 1 if step == "N" else -1
        if height == 0:
            require(position % 2 == 0, (word, position))
            return position // 2
    return None


def formula(word):
    k = first_return(word)
    core = list(word[1:])
    if k is None:
        return validate("".join(core) + "N")
    position = 2 * k - 1
    require(position <= len(core) and core[position - 1] == "E", (word, k))
    core[position - 1] = "N"
    return validate("".join(core) + "E")


def tableau(word):
    validate(word)
    return ([i for i, step in enumerate(word, 1) if step == "N"],
            [i for i, step in enumerate(word, 1) if step == "E"])


def from_tableau(rows):
    require(type(rows) is list and len(rows) == 2, rows)
    first, second = rows
    require(len(first) >= len(second) and first + second, rows)
    total = len(first) + len(second)
    require(sorted(first + second) == list(range(1, total + 1)), rows)
    require(all(first[i] < first[i + 1] for i in range(len(first) - 1)), rows)
    require(all(second[i] < second[i + 1] for i in range(len(second) - 1)), rows)
    require(all(first[i] < second[i] for i in range(len(second))), rows)
    letters = ["?"] * total
    for value in first:
        letters[value - 1] = "N"
    for value in second:
        letters[value - 1] = "E"
    return validate("".join(letters))


def jdt(word):
    rows = tableau(word)
    total = len(word)
    rows[0][0] = None
    row = column = 0
    down = None
    while True:
        choices = []
        if column + 1 < len(rows[row]):
            choices.append((rows[row][column + 1], row, column + 1))
        if row == 0 and column < len(rows[1]):
            choices.append((rows[1][column], 1, column))
        choices = [choice for choice in choices if choice[0] is not None]
        if not choices:
            break
        _, nr, nc = min(choices)
        if row == 0 and nr == 1:
            require(down is None, word)
            down = column + 1
        rows[row][column] = rows[nr][nc]
        rows[nr][nc] = None
        row, column = nr, nc
    rows[row][column] = total + 1
    return from_tableau([[value - 1 for value in row] for row in rows]), down


def promotion_record(word):
    image, down = jdt(word)
    k = first_return(word)
    require(image == formula(word) and down == k, (word, image, down, k))
    p, q = word.count("N"), word.count("E")
    require((image.count("N"), image.count("E")) == (p, q), word)
    delta = inversion(image) - inversion(word)
    require(delta == (p + 1 - 2 * k if k is not None else -q), (word, image, delta))
    record = {"word": word, "image": image, "first_return_k": k,
              "inversion_delta": delta}
    if len(word) % 2 == 0:
        before, after = area(word), area(image)
        require(after - before == delta, (word, image, before, after, delta))
        record.update({"area": before, "image_area": after})
    return record



def local_covers(word):
    validate(word)
    result=[]
    for i in range(1,len(word)):
        if word[i-1:i+1]=='EN':
            image=word[:i-1]+'NE'+word[i+1:]
            validate(image)
            require(area(image)==area(word)+1,(word,image))
            result.append(image)
    if word.endswith('E'):
        image=word[:-1]+'N'
        validate(image)
        require(area(image)==area(word)+1,(word,image))
        result.append(image)
    return result


def central(m):
    require(type(m) is int and m>=0,m)
    return math.comb(2*m,m)


def catalan(j):
    require(type(j) is int and j>=0,j)
    return math.comb(2*j,j)//(j+1)


def convolution(order):
    left=sum(catalan(j)*central(order-j) for j in range(order+1))
    right=central(order+1)//2
    require(left==right,(order,left,right))


def finite_pairs(n):
    return {(k,t):catalan(k-1)*catalan(t-1)*central(n-k-t)
            for k in range(1,n) for t in range(1,n-k+1)}


def no_return_by_k(n):
    return {k:catalan(k-1)*central(n-k)//2 for k in range(1,n)}


def finite_by_t(n):
    return {t:catalan(t-1)*central(n-t)//2 for t in range(1,n)}


def defect_polynomial(n):
    result=collections.Counter()
    for t,value in finite_by_t(n).items():
        result[2*t-1]+=value
        result[2*n-2*t]+=value
    return dict(sorted(result.items()))


def expected_counts(n):
    pairs=finite_pairs(n)
    none=no_return_by_k(n)
    by_t=finite_by_t(n)
    poly=defect_polynomial(n)
    total=central(n)//2-catalan(n-1)
    finite=sum(pairs.values())
    infinite=sum(none.values())
    require(finite==infinite and finite+infinite==total,n)
    for t in range(1,n):
        require(sum(v for (k,u),v in pairs.items() if u==t)==by_t[t]==none[t],(n,t))
    require(sum(poly.values())==total,n)
    require(all(poly[e]==poly.get(2*n-1-e,0) for e in poly),n)
    mass=sum(e*v for e,v in poly.items())
    valleys=(n-1)*central(n)//2
    require(mass==valleys,n)
    require(2*mass==(2*n-1)*total,n)
    require(central(n)==2*(2*n-1)*catalan(n-1),n)
    return {'cutting_valleys':total,'finite_return_cutting_valleys':finite,
            'no_return_cutting_valleys':infinite,'total_abs_defect':mass,
            'all_valley_edges':valleys}


def update(digest,record):
    digest.update(json.dumps(record,sort_keys=True,separators=(',',':')).encode())
    digest.update(b'\n')


def cutting_record(word,promotions=None):
    validate(word)
    require(len(word)%2==0,word)
    n=len(word)//2
    k=first_return(word)
    if k is None or k>=n or word[2*k-1:2*k+1]!='EN':
        return None
    start=2*k-1
    cover=word[:start]+'NE'+word[start+2:]
    require(cover in local_covers(word),(word,cover))
    if promotions is None:
        promotions={w:promotion_record(w) for w in (word,cover)}
    left,right=promotions[word],promotions[cover]
    ell=first_return(cover)
    suffix=word[2*k:]
    require(len(suffix)==2*(n-k) and suffix.startswith('N'),(word,suffix))
    h=first_return(suffix)
    require((ell is None and h is None) or (h is not None and ell==k+h),
            (word,cover,k,ell,h))
    gap=right['image_area']-left['image_area']
    expected=1-2*h if h is not None else 2*k-2*n
    require(gap==expected<0,(word,cover,gap,expected))
    require(right['image'] not in local_covers(left['image']),(word,cover))
    return {'word':word,'cover':cover,'primitive_dyck_prefix':word[:2*k],
            'nonnegative_suffix':suffix,'first_return_k':k,
            'suffix_first_return_h':h,'cover_first_return_ell':ell,
            'finite_return_gap_t':h,'promoted_area_gap':gap,
            'defect_magnitude':-gap}


def regression(max_n):
    require(type(max_n) is int and 1<=max_n<=8,max_n)
    reports=[]
    for n in range(1,max_n+1):
        path_list=paths(n)
        promotions={word:promotion_record(word) for word in path_list}
        pairs=collections.Counter(); none=collections.Counter()
        by_t=collections.Counter(); poly=collections.Counter()
        rows=hashlib.sha256()
        for word in path_list:
            record=cutting_record(word,promotions)
            if record is None:
                continue
            k,h=record['first_return_k'],record['suffix_first_return_h']
            magnitude=record['defect_magnitude']
            if h is None:
                none[k]+=1
                require(magnitude==2*(n-k),record)
            else:
                pairs[(k,h)]+=1; by_t[h]+=1
                require(magnitude==2*h-1,record)
            poly[magnitude]+=1
            update(rows,record)
        ep=finite_pairs(n); en=no_return_by_k(n); et=finite_by_t(n)
        require(dict(pairs)==ep,(n,pairs,ep))
        require({k:none[k] for k in range(1,n)}==en,n)
        require({t:by_t[t] for t in range(1,n)}==et,n)
        require(dict(sorted(poly.items()))==defect_polynomial(n),n)
        expected=expected_counts(n)
        mass=sum(e*v for e,v in poly.items())
        require(mass==expected['total_abs_defect']==expected['all_valley_edges'],n)
        reports.append({
            'n':n,'paths_checked':len(path_list),
            'cutting_valleys_checked':sum(poly.values()),
            'finite_return_cutting_valleys':sum(pairs.values()),
            'no_return_cutting_valleys':sum(none.values()),
            'finite_by_original_k_and_return_gap_t':{
                f'{k},{t}':pairs[(k,t)] for k,t in sorted(ep)},
            'no_return_by_original_k':{str(k):none[k] for k in range(1,n)},
            'finite_by_return_gap_t':{str(t):by_t[t] for t in range(1,n)},
            'defect_magnitude_coefficients':{str(e):poly[e] for e in sorted(poly)},
            'palindrome_partner_exponent_sum':2*n-1,
            'defect_palindrome_checked':True,'total_abs_defect':mass,
            'all_valley_edges':expected['all_valley_edges'],
            'total_defect_mass_equals_all_valley_edges':True,
            'mean_abs_defect_identity_checked':True,
            'return_defect_rows_sha256':rows.hexdigest(),
            'finite_regression_not_general_proof':True})
        for key in ('cutting_valleys','finite_return_cutting_valleys','no_return_cutting_valleys'):
            field=key+'_checked' if key=='cutting_valleys' else key
            require(reports[-1][field]==expected[key],(n,key))
    if max_n==8:
        require(sum(r['cutting_valleys_checked'] for r in reports)==8162,reports)
        require(sum(r['finite_return_cutting_valleys'] for r in reports)==4081,reports)
        require(sum(r['no_return_cutting_valleys'] for r in reports)==4081,reports)
        require(sum(r['total_abs_defect'] for r in reports)==58283,reports)
    return reports


def representatives():
    finite=cutting_record('NENE'); infinite=cutting_record('NENN')
    require(finite is not None and finite['suffix_first_return_h']==1
            and finite['promoted_area_gap']==-1,finite)
    require(infinite is not None and infinite['suffix_first_return_h'] is None
            and infinite['promoted_area_gap']==-2,infinite)
    return {'finite_return':finite,'no_return':infinite,
            'defect_polynomials':{str(n):{str(e):v for e,v in defect_polynomial(n).items()}
                                  for n in range(1,5)}}


def expected_analysis(max_n):
    require(type(max_n) is int and 1<=max_n<=8,max_n)
    for n in range(1,81):
        expected_counts(n)
    for order in range(41):
        convolution(order)
    return {'metadata':{
        'witness_kind':'return-defects-round35-v1','round':35,'date':'2026-11-30',
        'max_n':max_n,'general_theorem_reference':'成果.md §40',
        'construction_reads_target_coefficients':False,'target_file_read':False,
        'solver_used':False,'project_dependency':'promotion_covers.py',
        'closed_formulas_checked_through_order':80,
        'convolution_identities_checked_through_order':40,
        'general_results':[
            'For a cutting valley w=AQ, the cover return is k+h when Q has first return h, and is absent exactly when Q has no return.',
            'Finite joint counts are Catalan(k-1) Catalan(t-1) binomial(2n-2k-2t,n-k-t).',
            'The no-return count at fixed k is Catalan(k-1) binomial(2n-2k,n-k)/2.',
            'The defect-magnitude polynomial is palindromic under e -> 2n-1-e.',
            'Total cutting-valley defect mass equals all valley edges, (n-1)binomial(2n,n)/2.'],
        'path_level_defect_involution_constructed':False,
        'new_chains_added_to_official_family':0,'chain_count_or_coverage_changed':False,
        'natural_area_partner_found':False,'complete_path_decomposition':False,
        'finite_regressions_are_not_general_proofs':True},
        'return_defect_regression':regression(max_n),
        'representative_examples':representatives()}


def verify(path):
    raw=json.loads(Path(path).read_text(encoding='utf-8'))
    require(type(raw) is dict and set(raw)=={
        'metadata','return_defect_regression','representative_examples'},
        'unexpected top-level fields')
    metadata=raw.get('metadata',{})
    require(metadata.get('witness_kind')=='return-defects-round35-v1',metadata)
    require(metadata.get('construction_reads_target_coefficients') is False,metadata)
    require(metadata.get('target_file_read') is False,metadata)
    require(metadata.get('solver_used') is False,metadata)
    require(raw==expected_analysis(metadata.get('max_n')),
            'witness differs from independent standard-library reconstruction')
    rows=raw['return_defect_regression']
    return {'n_records':len(rows),
        'paths_checked':sum(r['paths_checked'] for r in rows),
        'cutting_valleys_checked':sum(r['cutting_valleys_checked'] for r in rows),
        'finite_return_cutting_valleys':sum(r['finite_return_cutting_valleys'] for r in rows),
        'no_return_cutting_valleys':sum(r['no_return_cutting_valleys'] for r in rows),
        'total_abs_defect':sum(r['total_abs_defect'] for r in rows),
        'target_file_read':False,'path_level_defect_involution_constructed':False,
        'new_chains_added_to_official_family':0,'natural_area_partner_claimed':False,
        'complete_decomposition_claimed':False}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('witness',type=Path)
    parser.add_argument('--sha256')
    args=parser.parse_args()
    if args.sha256:
        actual=hashlib.sha256(args.witness.read_bytes()).hexdigest()
        require(actual==args.sha256,(actual,args.sha256))
    print(json.dumps(verify(args.witness),ensure_ascii=False,indent=2))


if __name__=='__main__':
    main()
