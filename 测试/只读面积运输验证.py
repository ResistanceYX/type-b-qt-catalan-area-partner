#!/usr/bin/env python3
"""Independent standard-library verifier for 见证/运输/area-transport.json.

No project module or target file is imported/read and no file is written.
JDT, rotations, defect pairings and every area-transport digest are rebuilt.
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



def return_involution(word):
    validate(word)
    require(len(word)%2==0 and bool(word),word)
    height=0; zero=None; one=None
    for position,step in enumerate(word,1):
        height+=1 if step=='N' else -1
        if height==0 and zero is None:
            zero=position
        if height==1:
            one=position
    if zero is not None:
        require(zero%2==0 and word[zero-1]=='E',(word,zero))
        image=word[:zero-1]+'N'+word[zero:]
        validate(image)
        require(first_return(image) is None,(word,image))
        return image
    require(one is not None and one<len(word),(word,one))
    require(word[one]=='N',(word,one,word[one:one+1]))
    image=word[:one]+'E'+word[one+1:]
    validate(image)
    require(first_return(image)==(one+1)//2,(word,image))
    return image


def cutting_involution(word,promotions=None):
    record=cutting_record(word,promotions)
    if record is None:
        return None
    n=len(word)//2
    prefix=record['primitive_dyck_prefix']; suffix=record['nonnegative_suffix']
    h=record['suffix_first_return_h']
    if h is not None:
        primitive_r=suffix[:2*h]; tail=suffix[2*h:]
        combined=prefix+tail
        require(first_return(combined)==len(prefix)//2,(word,combined,prefix))
        changed=return_involution(combined)
        require(first_return(changed) is None,(word,changed))
        image=primitive_r+changed
        direction='finite_to_no_return'; parameter_t=h
    else:
        changed=return_involution(suffix)
        new_k=first_return(changed)
        require(new_k is not None,(word,changed))
        primitive_a=changed[:2*new_k]; tail=changed[2*new_k:]
        image=primitive_a+prefix+tail
        direction='no_return_to_finite'; parameter_t=record['first_return_k']
    output=cutting_record(image,promotions)
    require(output is not None,(word,image))
    require(image!=word,(word,image))
    if h is not None:
        require(output['suffix_first_return_h'] is None
                and output['first_return_k']==h,(record,output))
    else:
        require(output['suffix_first_return_h']==record['first_return_k'],(record,output))
    require(record['defect_magnitude']+output['defect_magnitude']==2*n-1,
            (record,output))
    return {'word':word,'image':image,'direction':direction,
            'return_parameter_t':parameter_t,
            'source_first_return_k':record['first_return_k'],
            'source_suffix_first_return_h':h,
            'image_first_return_k':output['first_return_k'],
            'image_suffix_first_return_h':output['suffix_first_return_h'],
            'source_defect_magnitude':record['defect_magnitude'],
            'image_defect_magnitude':output['defect_magnitude'],
            'defect_magnitude_sum':2*n-1}




def height(word):
    validate(word)
    return word.count('N')-word.count('E')


def last_primitive_suffix(word):
    validate(word)
    require(len(word)%2==0 and word.endswith('E'),word)
    terminal_height=height(word)
    level=0; visits=[]
    for position,step in enumerate(word[:-1],1):
        level+=1 if step=='N' else -1
        if level==terminal_height:
            visits.append(position)
    start=max(visits,default=0)
    require(start>0,(word,terminal_height,start))
    q,a=word[:start],word[start:]
    require(bool(q) and q.startswith('N') and len(a)%2==0,(word,q,a))
    require(height(a)==0 and first_return(a)==len(a)//2,(word,q,a))
    return q,a


def promoted_terminal(word,cover,promotions=None):
    validate(word)
    require(word.endswith('E') and cover==word[:-1]+'N',(word,cover))
    require(cover in local_covers(word),(word,cover))
    promotions=promotions or {}
    left=promotions.get(word) or promotion_record(word)
    right=promotions.get(cover) or promotion_record(cover)
    prefix=word[:-1]
    k=first_return(prefix)
    prefix_height=height(prefix)
    require(prefix_height>=1 and prefix_height%2==1,prefix)
    r=(prefix_height-1)//2
    preserved=right['image'] in local_covers(left['image'])
    require(preserved==(k is None and r==0),(word,cover,k,r,preserved))
    gap=right['image_area']-left['image_area']
    require(gap==(1 if preserved else 2),(word,cover,gap,preserved))
    return {'word':word,'cover':cover,'word_image':left['image'],
            'cover_image':right['image'],
            'kind':'preserved_terminal' if preserved else 'nonpreserved_terminal',
            'prefix_first_return_k':k,'prefix_height_parameter_r':r,
            'image_area_gap':gap}


def terminal_record(word,promotions=None):
    validate(word)
    require(len(word)%2==0,word)
    if not word.endswith('E'):
        return None
    cover=word[:-1]+'N'
    record=promoted_terminal(word,cover,promotions)
    if record['kind']!='nonpreserved_terminal':
        return None
    q,a=last_primitive_suffix(word)
    source_word=a+q
    source=cutting_record(source_word,promotions)
    require(source is not None,(word,q,a,source_word))
    require(source['primitive_dyck_prefix']==a
            and source['nonnegative_suffix']==q,(word,source,q,a))
    return {'terminal_word':word,'terminal_cover':cover,'cutting_word':source_word,
            'cutting_cover':source['cover'],'nonnegative_prefix_q':q,
            'primitive_dyck_suffix_a':a,'first_return_k':len(a)//2,
            'suffix_first_return_h':source['suffix_first_return_h'],
            'suffix_height':height(q),'terminal_promoted_area_gap':record['image_area_gap']}


def rotation_record(word,promotions=None):
    source=cutting_record(word,promotions)
    if source is None:
        return None
    n=len(word)//2
    a=source['primitive_dyck_prefix']; q=source['nonnegative_suffix']
    k=source['first_return_k']; h=source['suffix_first_return_h']
    rotated=q+a; rotated_cover=rotated[:-1]+'N'
    terminal=promoted_terminal(rotated,rotated_cover,promotions)
    require(terminal['kind']=='nonpreserved_terminal',(word,rotated,terminal))
    require(last_primitive_suffix(rotated)==(q,a),(word,rotated,q,a))
    inverse=terminal_record(rotated,promotions)
    require(inverse is not None and inverse['cutting_word']==word,(word,inverse))
    promotions=promotions or {}
    left=promotions.get(word) or promotion_record(word)
    right=promotions.get(rotated) or promotion_record(rotated)
    left_cover=promotions.get(source['cover']) or promotion_record(source['cover'])
    right_cover=promotions.get(rotated_cover) or promotion_record(rotated_cover)
    require(first_return(rotated)==h,(word,rotated,h))
    require(first_return(rotated_cover)==h,(word,rotated_cover,h))
    suffix_height=height(q)
    lower_delta=area(rotated)-area(word)
    promoted_lower_delta=right['image_area']-left['image_area']
    promoted_cover_delta=right_cover['image_area']-left_cover['image_area']
    expected_lower=k*suffix_height
    if h is not None:
        expected_promoted_lower=expected_lower+2*(k-h)
        expected_promoted_cover=expected_lower+2*k+1
    else:
        expected_promoted_lower=expected_lower+2*k-(2*n+1)
        expected_promoted_cover=expected_lower+1
    require(lower_delta==expected_lower,(word,rotated,lower_delta,expected_lower))
    require(promoted_lower_delta==expected_promoted_lower,
            (word,rotated,promoted_lower_delta,expected_promoted_lower))
    require(promoted_cover_delta==expected_promoted_cover,
            (word,rotated,promoted_cover_delta,expected_promoted_cover))
    require(area(source['cover'])==area(word)+1
            and area(rotated_cover)==area(rotated)+1,(word,rotated))
    require(terminal['image_area_gap']==2,terminal)
    return {'word':word,'cover':source['cover'],'rotated_word':rotated,
            'rotated_cover':rotated_cover,'primitive_dyck_prefix':a,
            'nonnegative_suffix':q,'first_return_k':k,'suffix_first_return_h':h,
            'suffix_height':suffix_height,'source_area':left['area'],
            'rotated_area':right['area'],'source_promoted_area':left['image_area'],
            'rotated_promoted_area':right['image_area'],
            'source_cover_promoted_area':left_cover['image_area'],
            'rotated_cover_promoted_area':right_cover['image_area'],
            'lower_area_delta':lower_delta,'promoted_lower_area_delta':promoted_lower_delta,
            'promoted_cover_area_delta':promoted_cover_delta,
            'terminal_promoted_area_gap':terminal['image_area_gap']}


def defect_area_record(word,promotions=None):
    source=cutting_record(word,promotions)
    if source is None:
        return None
    pair=cutting_involution(word,promotions)
    require(pair is not None,word)
    image=pair['image']; target=cutting_record(image,promotions)
    require(target is not None,pair)
    promotions=promotions or {}
    left=promotions.get(word) or promotion_record(word)
    right=promotions.get(image) or promotion_record(image)
    left_cover=promotions.get(source['cover']) or promotion_record(source['cover'])
    right_cover=promotions.get(target['cover']) or promotion_record(target['cover'])
    lower_delta=area(image)-area(word)
    promoted_lower_delta=right['image_area']-left['image_area']
    promoted_cover_delta=right_cover['image_area']-left_cover['image_area']
    n=len(word)//2; t=pair['return_parameter_t']
    if pair['direction']=='finite_to_no_return':
        finite_k=source['first_return_k']; sign=1
        require(source['suffix_first_return_h']==t,pair)
    else:
        finite_k=target['first_return_k']; sign=-1
        require(target['suffix_first_return_h']==t
                and source['first_return_k']==t,pair)
    tail_semilength=n-finite_k-t
    require(tail_semilength>=0,(word,image,finite_k,t,n))
    expected_lower=sign*(2*tail_semilength+1)
    expected_promoted_lower=sign*2*(n-2*t+1)
    expected_promoted_cover=sign
    require(lower_delta==expected_lower,(word,image,lower_delta,expected_lower))
    require(promoted_lower_delta==expected_promoted_lower,
            (word,image,promoted_lower_delta,expected_promoted_lower))
    require(promoted_cover_delta==expected_promoted_cover,
            (word,image,promoted_cover_delta,expected_promoted_cover))
    return {'word':word,'cover':source['cover'],'image':image,
            'image_cover':target['cover'],'direction':pair['direction'],
            'finite_side_first_return_k':finite_k,'return_parameter_t':t,
            'finite_side_tail_semilength_u':tail_semilength,
            'source_area':left['area'],'image_area':right['area'],
            'source_promoted_area':left['image_area'],
            'image_promoted_area':right['image_area'],
            'source_cover_promoted_area':left_cover['image_area'],
            'image_cover_promoted_area':right_cover['image_area'],
            'lower_area_delta':lower_delta,'promoted_lower_area_delta':promoted_lower_delta,
            'promoted_cover_area_delta':promoted_cover_delta,
            'defect_magnitude_sum':pair['defect_magnitude_sum']}


def integer_counter(counter):
    return {str(key):counter[key] for key in sorted(counter)}


def regression(max_n):
    require(type(max_n) is int and 1<=max_n<=8,max_n)
    rotation_reports=[]; defect_reports=[]
    for n in range(1,max_n+1):
        path_list=paths(n)
        promotions={word:promotion_record(word) for word in path_list}
        rotation_digest=hashlib.sha256(); inverse_digest=hashlib.sha256()
        defect_digest=hashlib.sha256()
        rotated_images=set(); terminal_images=set()
        finite=no_return=0
        lower_distribution=collections.Counter()
        promoted_lower_distribution=collections.Counter()
        promoted_cover_distribution=collections.Counter()
        defect_lower_distribution=collections.Counter()
        defect_promoted_lower_distribution=collections.Counter()
        defect_cover_distribution=collections.Counter()
        defect_finite=defect_no_return=0
        for word in path_list:
            source=cutting_record(word,promotions)
            if source is not None:
                record=rotation_record(word,promotions)
                require(record is not None,word)
                rotated=record['rotated_word']
                require(rotated not in rotated_images,(word,rotated))
                rotated_images.add(rotated)
                if record['suffix_first_return_h'] is None:
                    no_return+=1
                else:
                    finite+=1
                lower_distribution[record['lower_area_delta']]+=1
                promoted_lower_distribution[record['promoted_lower_area_delta']]+=1
                promoted_cover_distribution[record['promoted_cover_area_delta']]+=1
                update(rotation_digest,record)
                area_record=defect_area_record(word,promotions)
                require(area_record is not None,word)
                if area_record['direction']=='finite_to_no_return':
                    defect_finite+=1
                else:
                    defect_no_return+=1
                defect_lower_distribution[area_record['lower_area_delta']]+=1
                defect_promoted_lower_distribution[area_record['promoted_lower_area_delta']]+=1
                defect_cover_distribution[area_record['promoted_cover_area_delta']]+=1
                update(defect_digest,area_record)
            if word.endswith('E'):
                inverse=terminal_record(word,promotions)
                if inverse is not None:
                    require(word not in terminal_images,word)
                    terminal_images.add(word)
                    update(inverse_digest,inverse)
        expected=central(n)//2-catalan(n-1)
        require(rotated_images==terminal_images,(n,'rotation image mismatch'))
        require(len(rotated_images)==finite+no_return==expected,n)
        require(defect_finite==defect_no_return
                and defect_finite+defect_no_return==expected,n)
        require(set(defect_cover_distribution)<={1,-1},defect_cover_distribution)
        require(defect_cover_distribution[1]==defect_finite
                and defect_cover_distribution[-1]==defect_no_return,
                defect_cover_distribution)
        rotation_reports.append({'n':n,'paths_checked':len(path_list),
            'cutting_valleys_checked':expected,
            'nonpreserved_terminal_edges_checked':len(terminal_images),
            'unique_rotated_words':len(rotated_images),
            'inverse_decompositions_checked':len(terminal_images),
            'rotation_image_set_equals_nonpreserved_terminals':True,
            'finite_return_suffixes':finite,'no_return_suffixes':no_return,
            'lower_area_delta_distribution':integer_counter(lower_distribution),
            'promoted_lower_area_delta_distribution':integer_counter(promoted_lower_distribution),
            'promoted_cover_area_delta_distribution':integer_counter(promoted_cover_distribution),
            'rotation_rows_sha256':rotation_digest.hexdigest(),
            'inverse_rotation_rows_sha256':inverse_digest.hexdigest(),
            'finite_regression_not_general_proof':True})
        defect_reports.append({'n':n,'paths_checked':len(path_list),
            'directed_defect_edges_checked':defect_finite+defect_no_return,
            'finite_to_no_return_edges_checked':defect_finite,
            'no_return_to_finite_edges_checked':defect_no_return,
            'lower_area_delta_distribution':integer_counter(defect_lower_distribution),
            'promoted_lower_area_delta_distribution':integer_counter(defect_promoted_lower_distribution),
            'promoted_cover_area_delta_distribution':integer_counter(defect_cover_distribution),
            'unit_promoted_cover_transport_checked':defect_finite+defect_no_return,
            'defect_area_rows_sha256':defect_digest.hexdigest(),
            'finite_regression_not_general_proof':True})
    if max_n==8:
        require(sum(r['paths_checked'] for r in rotation_reports)==17576,rotation_reports)
        require(sum(r['cutting_valleys_checked'] for r in rotation_reports)==8162,
                rotation_reports)
        require(sum(r['nonpreserved_terminal_edges_checked'] for r in rotation_reports)==8162,
                rotation_reports)
        require(sum(r['directed_defect_edges_checked'] for r in defect_reports)==8162,
                defect_reports)
        require(sum(r['unit_promoted_cover_transport_checked'] for r in defect_reports)==8162,
                defect_reports)
    return {'rotation':rotation_reports,'defect_area':defect_reports}


def representatives():
    no_return=rotation_record('NENN')
    require(no_return is not None,'NENN rotation missing')
    require((no_return['rotated_word'],no_return['lower_area_delta'],
             no_return['promoted_lower_area_delta'],no_return['promoted_cover_area_delta'])
            ==('NNNE',2,-1,3),no_return)
    require((no_return['source_promoted_area'],no_return['rotated_promoted_area'],
             no_return['source_cover_promoted_area'],no_return['rotated_cover_promoted_area'])
            ==(3,2,1,4),no_return)
    finite=rotation_record('NNEENENE')
    require(finite is not None
            and (finite['rotated_word'],finite['lower_area_delta'],
                 finite['promoted_lower_area_delta'],finite['promoted_cover_area_delta'])
            ==('NENENNEE',0,2,5),finite)
    defect=defect_area_record('NENE')
    require(defect is not None
            and (defect['image'],defect['lower_area_delta'],
                 defect['promoted_lower_area_delta'],defect['promoted_cover_area_delta'])
            ==('NENN',1,2,1),defect)
    reverse=defect_area_record('NENN')
    require(reverse is not None
            and (reverse['image'],reverse['lower_area_delta'],
                 reverse['promoted_lower_area_delta'],reverse['promoted_cover_area_delta'])
            ==('NENE',-1,-2,-1),reverse)
    return {'rotation_no_return':no_return,'rotation_finite_return':finite,
        'defect_involution_finite_to_no_return':defect,
        'defect_involution_no_return_to_finite':reverse,
        'promotion_area_field_counterexample':{
            'word':'NENN','rotated_word':'NNNE','ordinary_lower_area_delta':2,
            'promoted_lower_area_delta':-1,'old_equal_delta_claim_refuted':True,
            'correct_promotion_field':'image_area','incorrectly_used_field':'area'}}


def expected_analysis(max_n):
    require(type(max_n) is int and 1<=max_n<=8,max_n)
    for n in range(1,81):
        expected=expected_counts(n)
        require(expected['cutting_valleys']==central(n)//2-catalan(n-1),n)
    reg=regression(max_n)
    return {'metadata':{
        'witness_kind':'area-transport-round37-v1','round':37,'date':'2026-11-30',
        'max_n':max_n,'general_theorem_reference':'成果.md §42',
        'construction_reads_target_coefficients':False,'target_file_read':False,
        'solver_used':False,'project_dependencies':['promotion_covers.py',
            'return_defects.py','defect_involution.py'],
        'closed_formulas_checked_through_order':80,
        'general_results':[
            'AQ -> QA bijects cutting valleys with nonpreserved terminal edges.',
            'The inverse split is at the last visit to the terminal height before the end.',
            'The ordinary lower area delta is k times the terminal height of Q.',
            'Promoted lower and cover area deltas have exact finite/no-return formulas.',
            'The defect involution has lower delta 2u+1, promoted lower delta 2(n-2t+1), and promoted cover delta 1 in the finite-to-no-return direction.'],
        'cutting_to_nonpreserved_terminal_bijection_constructed':True,
        'nonpreserved_terminal_edges_included':True,'area_preservation_claimed':False,
        'promoted_lower_area_preserved':False,
        'unit_promoted_cover_transport_for_defect_involution':True,
        'unit_defect_valley_edge_bijection_constructed':False,
        'new_chains_added_to_official_family':0,'chain_count_or_coverage_changed':False,
        'natural_area_partner_found':False,'complete_path_decomposition':False,
        'finite_regressions_are_not_general_proofs':True},
        'rotation_regression':reg['rotation'],'defect_area_regression':reg['defect_area'],
        'representative_examples':representatives()}


def verify(path):
    raw=json.loads(Path(path).read_text(encoding='utf-8'))
    require(type(raw) is dict and set(raw)=={'metadata','rotation_regression',
        'defect_area_regression','representative_examples'},'unexpected top-level fields')
    metadata=raw.get('metadata',{})
    require(metadata.get('witness_kind')=='area-transport-round37-v1',metadata)
    require(metadata.get('construction_reads_target_coefficients') is False,metadata)
    require(metadata.get('target_file_read') is False,metadata)
    require(metadata.get('solver_used') is False,metadata)
    require(raw==expected_analysis(metadata.get('max_n')),
            'witness differs from independent standard-library reconstruction')
    rotations=raw['rotation_regression']; defects=raw['defect_area_regression']
    return {'n_records':len(rotations),
        'paths_checked':sum(r['paths_checked'] for r in rotations),
        'cutting_valleys_checked':sum(r['cutting_valleys_checked'] for r in rotations),
        'nonpreserved_terminal_edges_checked':sum(
            r['nonpreserved_terminal_edges_checked'] for r in rotations),
        'directed_defect_edges_checked':sum(r['directed_defect_edges_checked'] for r in defects),
        'target_file_read':False,'cutting_to_nonpreserved_terminal_bijection_constructed':True,
        'area_preservation_claimed':False,'new_chains_added_to_official_family':0,
        'natural_area_partner_claimed':False,'complete_decomposition_claimed':False}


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
