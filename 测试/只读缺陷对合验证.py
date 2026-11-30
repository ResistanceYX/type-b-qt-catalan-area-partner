#!/usr/bin/env python3
"""Independent standard-library verifier for 见证/运输/defect-involution.json.

No project module or target file is imported/read and no file is written.
JDT, return involutions, cutting-valley pairings and digests are rebuilt.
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


def regression(max_n):
    require(type(max_n) is int and 1<=max_n<=8,max_n)
    word_reports=[]; cutting_reports=[]
    for n in range(1,max_n+1):
        path_list=paths(n)
        promotions={word:promotion_record(word) for word in path_list}
        word_rows=hashlib.sha256(); cutting_rows=hashlib.sha256()
        returned=0; finite_by_t=collections.Counter(); none_by_t=collections.Counter()
        finite=none=0
        for word in path_list:
            changed=return_involution(word)
            had_return=first_return(word) is not None
            returned+=had_return
            require((first_return(changed) is not None)!=had_return,(word,changed))
            require(return_involution(changed)==word,(word,changed))
            require(changed!=word,word)
            update(word_rows,{'word':word,'image':changed,'source_has_return':had_return})
            source=cutting_record(word,promotions)
            if source is None:
                continue
            record=cutting_involution(word,promotions)
            require(record is not None,word)
            image=record['image']
            inverse=cutting_involution(image,promotions)
            require(inverse is not None and inverse['image']==word,(word,image,inverse))
            t=record['return_parameter_t']
            if record['direction']=='finite_to_no_return':
                finite+=1; finite_by_t[t]+=1
                require(source['suffix_first_return_h']==t,record)
            else:
                none+=1; none_by_t[t]+=1
                require(source['first_return_k']==t,record)
            update(cutting_rows,record)
        total=len(path_list)
        require(2*returned==total,(n,returned,total))
        # Avoid shadowing the formula function by the directional counter.
        expected_t=globals()['finite_by_t'](n)
        expected_none=no_return_by_k(n)
        require({t:finite_by_t[t] for t in range(1,n)}==expected_t,n)
        require({t:none_by_t[t] for t in range(1,n)}==expected_none,n)
        require(finite==none and finite+none==central(n)//2-catalan(n-1),n)
        word_reports.append({'m':n,'nonnegative_words_checked':total,
            'with_return':returned,'without_return':total-returned,
            'return_status_switches_checked':total,'involutive_words_checked':total,
            'fixed_points':0,'return_involution_rows_sha256':word_rows.hexdigest(),
            'finite_regression_not_general_proof':True})
        cutting_reports.append({'n':n,'paths_checked':total,
            'cutting_valleys_checked':finite+none,
            'finite_to_no_return_edges_checked':finite,
            'no_return_to_finite_edges_checked':none,
            'unordered_defect_pairs_checked':(finite+none)//2,
            'finite_to_no_return_by_t':{str(t):finite_by_t[t] for t in range(1,n)},
            'no_return_to_finite_by_t':{str(t):none_by_t[t] for t in range(1,n)},
            'defect_magnitude_sum':2*n-1,'defect_pairing_checked':finite+none,
            'involutive_cutting_valleys_checked':finite+none,'fixed_points':0,
            'cutting_involution_rows_sha256':cutting_rows.hexdigest(),
            'nonpreserved_terminal_edges_included':False,
            'finite_regression_not_general_proof':True})
    if max_n==8:
        require(sum(r['nonnegative_words_checked'] for r in word_reports)==17576,word_reports)
        require(sum(r['cutting_valleys_checked'] for r in cutting_reports)==8162,cutting_reports)
        require(sum(r['unordered_defect_pairs_checked'] for r in cutting_reports)==4081,
                cutting_reports)
    return {'nonnegative_words':word_reports,'cutting_valleys':cutting_reports}


def representatives():
    pairs=[('NENN','NNNN'),('NENE','NNNE'),('NNEE','NNEN'),
           ('NNNN','NENN'),('NNNE','NENE'),('NNEN','NNEE')]
    return_examples=[]
    for source,expected in pairs:
        image=return_involution(source)
        require(image==expected and return_involution(image)==source,(source,image,expected))
        return_examples.append({'word':source,'image':image})
    finite=cutting_involution('NENE'); infinite=cutting_involution('NENN')
    require(finite is not None and infinite is not None,(finite,infinite))
    require(finite['image']=='NENN' and infinite['image']=='NENE',(finite,infinite))
    source='NNEENN'; record=cutting_involution(source)
    require(record is not None and record['image']=='NENNEE',record)
    naive='NNEENE'; naive_record=cutting_involution(naive)
    require(naive_record is not None and naive_record['image']=='NENNEN',naive_record)
    require(naive_record['image']!=source,(source,naive_record))
    require((area('NENN'),area('NNNN'))==(1,4),'area counterexample changed')
    return {'return_involution':return_examples,
        'cutting_defect_pair':{'finite':finite,'no_return':infinite},
        'concatenation_order_counterexample':{
            'no_return_input':source,'correct_image':record['image'],
            'naive_block_rotation_image':naive,
            'naive_image_mapped_again':naive_record['image'],
            'naive_rule_is_not_inverse':True},
        'area_nonpreservation_example':{'word':'NENN','image':'NNNN',
            'area':area('NENN'),'image_area':area('NNNN')}}


def expected_analysis(max_n):
    require(type(max_n) is int and 1<=max_n<=8,max_n)
    for n in range(1,81):
        expected_counts(n)
    reg=regression(max_n)
    return {'metadata':{
        'witness_kind':'defect-involution-round36-v1','round':36,'date':'2026-11-30',
        'max_n':max_n,'general_theorem_reference':'成果.md §41',
        'construction_reads_target_coefficients':False,'target_file_read':False,
        'solver_used':False,'project_dependencies':['promotion_covers.py','return_defects.py'],
        'closed_formulas_checked_through_order':80,
        'general_results':[
            'On nonempty even nonnegative words, switching the first-return E or the N after the last height-one visit is a fixed-point-free involution.',
            'The involution exchanges words with a zero-height return and return-free words.',
            'Cutting valleys admit a fixed-point-free path involution pairing defect magnitudes e and 2n-1-e.',
            'For every t, finite-return gap-t cutting valleys biject with no-return cutting valleys whose original first return is t.',
            'The Round 35 defect palindrome therefore has a path-level bijective proof.'],
        'path_level_defect_involution_constructed':True,'area_preservation_claimed':False,
        'unit_defect_valley_edge_bijection_constructed':False,
        'nonpreserved_terminal_edges_included':False,
        'new_chains_added_to_official_family':0,'chain_count_or_coverage_changed':False,
        'natural_area_partner_found':False,'complete_path_decomposition':False,
        'finite_regressions_are_not_general_proofs':True},
        'nonnegative_word_regression':reg['nonnegative_words'],
        'cutting_involution_regression':reg['cutting_valleys'],
        'representative_examples':representatives()}


def verify(path):
    raw=json.loads(Path(path).read_text(encoding='utf-8'))
    require(type(raw) is dict and set(raw)=={
        'metadata','nonnegative_word_regression','cutting_involution_regression',
        'representative_examples'},'unexpected top-level fields')
    metadata=raw.get('metadata',{})
    require(metadata.get('witness_kind')=='defect-involution-round36-v1',metadata)
    require(metadata.get('construction_reads_target_coefficients') is False,metadata)
    require(metadata.get('target_file_read') is False,metadata)
    require(metadata.get('solver_used') is False,metadata)
    require(raw==expected_analysis(metadata.get('max_n')),
            'witness differs from independent standard-library reconstruction')
    words=raw['nonnegative_word_regression']; rows=raw['cutting_involution_regression']
    return {'n_records':len(rows),
        'nonnegative_words_checked':sum(r['nonnegative_words_checked'] for r in words),
        'cutting_valleys_checked':sum(r['cutting_valleys_checked'] for r in rows),
        'unordered_defect_pairs_checked':sum(r['unordered_defect_pairs_checked'] for r in rows),
        'fixed_points':sum(r['fixed_points'] for r in words+rows),
        'target_file_read':False,'path_level_defect_involution_constructed':True,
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
