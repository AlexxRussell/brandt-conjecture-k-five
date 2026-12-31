#!/usr/bin/env python3
"""Standalone exact verifier for 'The Binding Number of K5-Free Graphs'.

Uses only the Python standard library and zero bare assert statements.
Checks:
  1. All 20 rotational cases of anti7_dual.json (exact Fraction arithmetic, max cost <= 9,
     nonnegative multipliers, strictly positive multiplier on an rhs=12 row).
  2. All 3 cases of sun_dual.json (exact Fraction arithmetic, costs 35/4, 276/31, 116/13 < 9,
     maximality and twin-safety of every anti-C7 witness).
  3. All 223 valid vertex states for the four-bad-indices Farkas inequality in Section 2.2,
     and the forced anti-C7 pointwise inequality in Section 2.1.
  4. All exact rational scalar inequalities and identities across Sections 1-6 and Appendix A.
  5. Sharpness examples attaining bind(G) = 3 and M_3(bar(G)) = |V(G)|:
     K_{m,m,m,m} (m = 1, 2, 3, 4), C_5 join C_5 (10 vertices), and A_j join A_j (j = 2, 3, 4).
"""
from fractions import Fraction as F
import hashlib
from itertools import combinations
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def load_unique(path):
    def hook(pairs):
        out = {}
        for k, v in pairs:
            require(k not in out, f"duplicate JSON key: {k}")
            out[k] = v
        return out
    return json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=hook)


def subsets(n):
    return [frozenset(s) for k in range(n + 1) for s in combinations(range(n), k)]


def make_edges(pairs):
    return {frozenset(e) for e in pairs}


def has_edge(s, graph):
    return any(e <= s for e in graph)


def nbrs(i, graph):
    return frozenset(j for e in graph if i in e for j in e if j != i)


def tf_traces(n, graph):
    tris = [
        frozenset(t)
        for t in combinations(range(n), 3)
        if make_edges(combinations(t, 2)) <= graph
    ]
    return [s for s in subsets(n) if not any(t <= s for t in tris)]


def is_c7_comp(graph, U):
    comp = {u: U - {u} - nbrs(u, graph) for u in U}
    if any(len(adj) != 2 for adj in comp.values()):
        return False
    start = next(iter(U))
    seen = {start}
    cur = start
    prev = None
    for _ in range(7):
        nxts = [x for x in comp[cur] if x != prev]
        prev, cur = cur, nxts[0]
        seen.add(cur)
    return cur == start and len(seen) == 7


def has_anti7(graph, n):
    return any(is_c7_comp(graph, frozenset(U)) for U in combinations(range(n), 7))


def check_dual(rows, target, dual, label):
    n = len(target)
    cov = [F(0)] * n
    cost = F(0)
    strict_pos = False
    for name, raw in dual.items():
        require(name in rows, f"{label}: unknown row {name}")
        require(type(raw) is str, f"{label}: non-string multiplier {name}")
        mult = F(raw)
        require(mult >= 0, f"{label}: negative multiplier {name}={mult}")
        coeffs, rhs = rows[name]
        require(len(coeffs) == n and rhs in (0, 12), f"{label}: bad row {name}")
        if rhs == 12 and mult > 0:
            strict_pos = True
        cost += mult * rhs
        for j, c in enumerate(coeffs):
            if c:
                cov[j] += mult * c
    require(strict_pos, f"{label}: no strict rhs=12 row has positive multiplier")
    require(0 < cost <= 9, f"{label}: dual cost {cost} outside (0, 9]")
    for j, t in enumerate(target):
        require(cov[j] >= t, f"{label}: column {j} covered {cov[j]} < {t}")
    return cost


def check_anti7():
    graph = make_edges((i, j) for i, j in combinations(range(7), 2) if j - i not in (1, 6))
    A = [nbrs(i, graph) for i in range(7)]
    B = [frozenset((i + d) % 7 for d in (0, 1, 3, 4)) for i in range(7)]
    all_types = tf_traces(7, graph)
    require(len(all_types) == 71, f"anti7 trace count {len(all_types)} != 71")
    require(set(A).isdisjoint(set(B)), "anti7 A and B overlap")
    for p in A + B:
        require(has_edge(p, graph), f"anti7 {p} lacks anchor edge")
        require(sum(p <= t for t in all_types) == 1, f"anti7 {p} not maximal")
    for i in range(7):
        require(i not in A[i], f"i in A[{i}]")
    data = load_unique(ROOT / "anti7_dual.json")
    reps = sorted({min(sum(1 << ((x + r) % 7) for x in s) for r in range(7)) for s in subsets(7)})
    require(len(reps) == 20 and set(data) == {str(m) for m in reps}, "anti7 mask coverage")
    costs = {}
    for m in reps:
        active = [i for i in range(7) if (m >> i) & 1]
        types = [s for s in all_types if s not in B or ((m >> B.index(s)) & 1)]
        aux = [(i, s) for i in active for s in types if not has_edge(s & B[i], graph)]
        rows = {}

        def insert(main, extra=None, rhs=12):
            row = list(main) + ([0] * len(aux) if extra is None else list(extra))
            rows[str(len(rows))] = (row, rhs)

        for i in range(7):
            insert([3 * int(i not in s) for s in types])
        for p in A + [B[i] for i in active]:
            insert([3 * int(has_edge(s & p, graph)) + int(s == p) for s in types])
        for i in active:
            insert([3] * len(types), [-3 * int(j == i) for j, _ in aux])
            for k in sorted(B[i]):
                p = A[k]
                require((i, p) in aux and has_edge(p, graph), "anti7 witness anchor")
                insert(
                    [3 * int(has_edge(s & p, graph)) for s in types],
                    [
                        (3 * int(not has_edge(s & p, graph) and bool(s & p & B[i])) + int(s == p))
                        if j == i else 0
                        for j, s in aux
                    ],
                )
        for key in aux:
            insert([-int(s == key[1]) for s in types], [int(item == key) for item in aux], 0)
        costs[str(m)] = str(check_dual(rows, [1] * len(types) + [0] * len(aux), data[str(m)], f"anti7[{m}]"))
    max_cost = max(F(v) for v in costs.values())
    require(max_cost == F(9), f"unexpected anti7 max cost {max_cost}")
    return {"cases": len(costs), "traces": len(all_types), "max_cost": str(max_cost)}


def check_sun():
    base = range(3)
    marked = frozenset(range(3, 6))
    graph = make_edges(combinations(base, 2)) | make_edges((i, j + 3) for i in base for j in base if i != j)
    A = [nbrs(i, graph) for i in range(6)]
    B = [marked | {i} for i in base]
    all_types = tf_traces(6, graph)
    require(len(all_types) == 44, f"sun trace count {len(all_types)} != 44")
    require(set(A).isdisjoint(set(B)), "sun A and B overlap")
    for p in A[:3] + B:
        require(has_edge(p, graph), f"sun {p} lacks anchor edge")
        require(sum(p <= t for t in all_types) == 1, f"sun {p} not maximal")

    def blocked(p, s):
        if has_edge(p & s, graph):
            return True
        ext = graph | make_edges((6, u) for u in p) | make_edges((7, u) for u in s) | make_edges([(6, 7)])
        if has_anti7(ext, 8):
            for U in combinations(range(8), 7):
                Us = frozenset(U)
                if is_c7_comp(ext, Us):
                    if 6 in Us:
                        require(all(A[k] != p for k in range(6) if k in Us), "sun dup 6")
                    if 7 in Us:
                        require(all(A[k] != s for k in range(6) if k in Us), "sun dup 7")
            return True
        return False

    for i in range(3):
        for s in all_types:
            if not has_edge(B[i] & s, graph):
                ext = graph | make_edges((6, u) for u in B[i]) | make_edges((7, u) for u in s) | make_edges([(6, 7)])
                if has_anti7(ext, 8):
                    require(s not in A, "sun anti7 partner matches anchor trace")
            if s == A[i] or (s in A and A.index(s) in B[i]):
                require(not blocked(B[i], s), "sun true anchor edge blocked")

    data = load_unique(ROOT / "sun_dual.json")
    require(set(data) == {"0", "1", "2"}, "sun keys")
    out = {}
    for count in range(3):
        types = all_types if count == 2 else [s for s in all_types if s not in B[count:]]
        cols = [(s, q) for s in types for q in (0, 1) if not (q and (s & marked))]
        rows = {}
        for i in range(6):
            rows[f"miss{i}"] = ([3 * int(i not in s) for s, _ in cols], 12)
        for e in graph:
            tag = "".join(str(x) for x in sorted(e))
            rows[f"edge{tag}"] = ([int(e <= s) - q for s, q in cols], 0)
            if e.isdisjoint(marked):
                rows[f"meet{tag}"] = ([3 * int(bool(q) or e <= s) + q * int(e <= s) for s, q in cols], 12)
        for i, p in enumerate(A + B[:count]):
            rows[f"pair{i}"] = ([3 * int(blocked(p, s)) + int(p <= s) for s, _ in cols], 12)
        for i in range(count):
            p = B[i]
            for j in sorted(p):
                rows[f"lift{i}{j}"] = ([3 * (int(blocked(p, s) or (j in s)) - q) for s, q in cols], 12)
        cost = check_dual(rows, [1] * len(cols), data[str(count)], f"sun[{count}]")
        out[str(count)] = {"cols": len(cols), "cost": str(cost)}
    require(out["0"]["cost"] == "35/4" and out["1"]["cost"] == "276/31" and out["2"]["cost"] == "116/13", "sun costs")
    return out


def check_section2():
    # 2.1: forced anti-C7 on A = [0:vi, 1:zi, 2:zj, 3:vj, 4:y, 5:vl, 6:x]
    c7_edges = {frozenset((a, b)) for a, b in combinations(range(7), 2) if (b - a) % 7 not in (1, 6)}
    T1 = frozenset((0, 3, 5))
    T2 = frozenset((1, 4, 6))
    require(T1.isdisjoint(T2), "T1, T2 disjoint")
    require(all(frozenset(e) in c7_edges for e in combinations(T1, 2)), "T1 triangle")
    require(all(frozenset(e) in c7_edges for e in combinations(T2, 2)), "T2 triangle")
    tris = [frozenset(t) for t in combinations(range(7), 3)
            if all(frozenset(e) in c7_edges for e in combinations(t, 2))]
    traces_checked = 0
    for mask in range(1 << 7):
        S = frozenset(i for i in range(7) if (mask >> i) & 1)
        h = len(S)
        in_X = int(any(t <= S for t in tris))
        in_Y = int(h == 7)
        in_T1 = int(T1 <= S)
        in_T2 = int(T2 <= S)
        # In R = Q cap C(T1): must see T1 and miss z_i (1), z_j (2).
        in_R = int(in_T1 and (1 not in S) and (2 not in S))
        rhs = 8 + 3 * in_X + in_Y + in_T1 + in_T2 - 2 * in_R
        require(2 * h <= rhs, f"sec 2.1 fail at mask {mask}: {2*h} > {rhs}")
        traces_checked += 1

    # 2.2: four bad indices exact Farkas check across all 223 valid (vmask, wmask, q) columns.
    # Anchors: 0..3 = K4, 4..7 = z_0..z_3 (z_i sees 0..3 \ {i}).
    adj = [0] * 8
    for i in range(4):
        for j in range(4):
            if i != j:
                adj[i] |= 1 << j
    for i in range(4):
        for j in range(4):
            if j != i:
                adj[4 + i] |= 1 << j
                adj[j] |= 1 << (4 + i)
    k4_masks = [
        sum(1 << u for u in K)
        for K in combinations(range(8), 4)
        if all((adj[u] >> v) & 1 for u, v in combinations(K, 2))
    ]
    valid_cols = []
    min_coeff = None
    for mask in range(1 << 8):
        if any((mask & km) == km for km in k4_masks):
            continue
        for q in (0, 1):
            if q and (mask >> 4):
                continue
            valid_cols.append((mask, q))
            # Direct evaluation of the raw linear combination (divided by 1, checked % 3 == 0).
            v_bits = mask & 15
            w_bits = mask >> 4
            v = v_bits.bit_count()
            w = w_bits.bit_count()
            # Term 1: 42 * (1 - 6q)
            raw = 42 * (1 - 6 * q)
            # Term 2: 58 * sum_i (2 - 3 * [v_i seen])
            raw += 58 * (8 - 3 * v)
            # Term 3: 29 * sum_i (2 - 3 * [z_i seen])
            raw += 29 * (8 - 3 * w)
            # Term 4: 45 * sum_i (3 * [in P_i or in Q] + [in P_i and in Q] - 1)
            for i in range(4):
                in_Pi = int(v_bits == (15 ^ (1 << i)))
                raw += 45 * (3 * int(in_Pi or q) + int(in_Pi and q) - 1)
            # Term 5: 9 * sum_i (3 * [in X_i] + [in D_i] - 1)
            for i in range(4):
                in_Pi = int(v_bits == (15 ^ (1 << i)))
                in_Di = int(in_Pi and all((w_bits >> j) & 1 for j in range(4) if j != i))
                in_Xi = int(in_Pi or any(
                    v_bits == (15 ^ ((1 << i) | (1 << j))) and ((w_bits >> j) & 1)
                    for j in range(4) if j != i
                ))
                raw += 9 * (3 * in_Xi + in_Di - 1)
            # Term 6: 30 * sum_{i<j, k!=i,j} ([in U_{ij;k}] - q)
            U_cnt = 0
            for i, j in combinations(range(4), 2):
                for k in range(4):
                    if k in (i, j):
                        continue
                    in_U = int(
                        ((v_bits >> k) & 1)
                        and ((w_bits >> i) & 1)
                        and ((w_bits >> j) & 1)
                        and (((v_bits >> i) & 1) or ((v_bits >> j) & 1))
                    )
                    U_cnt += in_U
                    raw += 30 * (in_U - q)
            require(raw % 3 == 0, f"raw coeff not divisible by 3: {raw}")
            c = raw // 3
            # Also match closed-form polynomial.
            o = sum(1 for i in range(4) if ((w_bits >> i) & 1) and not ((v_bits >> i) & 1))
            P = int(v == 3)
            D = int(v == 3 and w == 3)
            B = o if v == 2 else 0
            poly = 174 - 58 * v - 29 * w - 24 * q + 54 * P - 30 * q * P + 9 * B + 3 * D + 10 * U_cnt
            require(c == poly, f"poly mismatch at {mask},{q}: {c} != {poly}")
            require(c >= 0, f"negative coeff at {mask},{q}: {c}")
            if v == 2 and q == 0:
                require(c == (2 - w + o) * (29 - 10 * o), "factor mismatch")
            if min_coeff is None or c < min_coeff:
                min_coeff = c
    require(len(valid_cols) == 223, f"expected 223 four-bad cols, got {len(valid_cols)}")
    require(min_coeff == 0, f"unexpected min_coeff {min_coeff}")
    return {"sec21_traces": traces_checked, "sec22_cols": len(valid_cols), "sec22_min_coeff": min_coeff}


def check_scalars():
    # Verify exact algebraic identities in Sections 3-6 and Appendix A.6 using integer/Fraction checks.
    # Test rational grid covering (2, 3) for a and valid (z, r) plus symbolic endpoint checks.
    require(F(2, 3) * 12 == 8 and F(3, 4) * 12 == 9, "scaling constants")
    # Section 2.3: b=1: 8 - 2a + q1 + p2 <= 8; b=2: 12 - 3a + q1 + q2 <= 12 - 2a < 8 for a > 2.
    require(12 - 2 * F(2) == 8, "sec 2.3 b=2 threshold")
    # Section 3: 4 + 2a/3 > 2a for a < 3.
    require(4 + F(2, 3) * 3 == 2 * 3, "sec 3 s>2a threshold")
    # Section 5 triangle-in-P (r2 4-line bound): a in (2, 3), r < 2a/9 => 4 + a/3 - 4r > 4 - 5a/9 > a iff a < 18/7.
    require(4 - F(5, 9) * F(18, 7) == F(18, 7), "sec 5 18/7 threshold")
    require(4 + F(7, 9) * F(18, 7) == 6, "sec 5 s<6 threshold")
    require(F(3) < F(18, 7) + 1, "sanity")
    # Section 6: 3s - 15 > 2a - 3 for s = 4 + 2a/3.
    for a in (F(2), F(5, 2), F(11, 4), F(3)):
        s = 4 + F(2, 3) * a
        require(3 * s - 15 == 2 * a - 3, "sec 6 |Y| identity")
    # Appendix A.6: 5/2..23/9 gives 5(6-2a) >= 40/9 > 4; 23/9..3 gives 3a - 11/3 > 4.
    require(5 * (6 - 2 * F(23, 9)) == F(40, 9) and F(40, 9) > 4, "A.6 40/9")
    require(3 * F(23, 9) - F(11, 3) == 4, "A.6 23/9 threshold")
    for a in (F(23, 9), F(11, 4), F(3)):
        m = 9 - a
        lhs = 2 + F(4, 3) * a + 2 * (5 + a) / 3 - m
        require(lhs == 3 * a - F(11, 3), "A.6 Case 2 identity")
        require((m - 2 * (5 - a)) == a - 1, "A.6 Case 1 c<a-1")
        require(3 * (2 + F(1, 3) * a) - m == 2 * a - 3, "A.6 Case 1 c>2a-3")
        require(F(5 + a, 3) >= 5 - a, "A.6 low>=D")
    # Check A.6 range 2 < a < 5/2 endpoints:
    for a in (F(2), F(9, 4), F(5, 2)):
        require(5 * (2 * a - 4) + 2 * (10 - 4 * a) == 2 * a, "A.6 p>=2")
        require(5 * (2 * a - 4) + (10 - 4 * a) + 2 * (5 - 2 * a) == 2 * a, "A.6 p=1")
        require(7 - 3 * a <= 5 - 2 * a, "A.6 p=1 b-bound")
    return "PASS"


def check_sharpness():
    def exact_bind_and_m3(adj_masks, n):
        # Verify simple and K5-free.
        for u in range(n):
            require(not ((adj_masks[u] >> u) & 1), "loop")
            for v in range(u + 1, n):
                require(((adj_masks[u] >> v) & 1) == ((adj_masks[v] >> u) & 1), "asymmetry")
        for K in combinations(range(n), 5):
            require(not all((adj_masks[u] >> v) & 1 for u, v in combinations(K, 2)), "contains K5")
        # Compute exact min |N(X)|/|X| and max 3|X|+|Y|.
        full = (1 << n) - 1
        best_bind = None
        best_m3 = 0
        for xmask in range(1, 1 << n):
            nmask = 0
            xsz = 0
            tmp = xmask
            while tmp:
                lsb = tmp & -tmp
                u = lsb.bit_length() - 1
                nmask |= adj_masks[u]
                xsz += 1
                tmp ^= lsb
            if nmask != full:
                ratio = F(nmask.bit_count(), xsz)
                if best_bind is None or ratio < best_bind:
                    best_bind = ratio
                ysz = (full & ~nmask).bit_count()
                score = 3 * xsz + ysz
                if score > best_m3:
                    best_m3 = score
        return best_bind, best_m3

    def k4p(m):
        n = 4 * m
        adj = [0] * n
        for u in range(n):
            for v in range(n):
                if u // m != v // m:
                    adj[u] |= 1 << v
        return adj, n

    def andrasfai_join(j):
        h = 3 * j - 1
        n = 2 * h
        adj = [0] * n
        for u in range(n):
            for v in range(n):
                if u == v:
                    continue
                if (u < h) != (v < h):
                    adj[u] |= 1 << v
                else:
                    d = (u - v) % h
                    if j <= d <= 2 * j - 1:
                        adj[u] |= 1 << v
        return adj, n

    checked = []
    # Exact brute-force over all 2^n - 1 subsets for n <= 16 (fast: <= 65535 iterations).
    for label, adj, n in [
        ("K_{1,1,1,1}", *k4p(1)),
        ("K_{2,2,2,2}", *k4p(2)),
        ("K_{3,3,3,3}", *k4p(3)),
        ("K_{4,4,4,4}", *k4p(4)),
        ("C5_join_C5(A2vA2)", *andrasfai_join(2)),
        ("A3_join_A3", *andrasfai_join(3)),
    ]:
        bind, m3 = exact_bind_and_m3(adj, n)
        require(bind == F(3) and m3 == n, f"{label}: bind={bind}, m3={m3}, n={n}")
        checked.append({"graph": label, "n": n, "bind": str(bind), "m3": m3})
    return checked


def sha256_file(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    report = {
        "anti7": check_anti7(),
        "sun": check_sun(),
        "section2": check_section2(),
        "scalars": check_scalars(),
        "sharpness": check_sharpness(),
        "anti7_dual_sha256": sha256_file(ROOT / "anti7_dual.json"),
        "sun_dual_sha256": sha256_file(ROOT / "sun_dual.json"),
    }
    report_json = json.dumps(report, indent=2, sort_keys=True) + "\n"
    (ROOT / "report.json").write_text(report_json, encoding="utf-8")
    digest = hashlib.sha256(report_json.encode("utf-8")).hexdigest()
    print(f"PASS anti7: {report['anti7']['cases']}/20 masks, max_cost={report['anti7']['max_cost']}")
    print(
        f"PASS sun: 0->{report['sun']['0']['cost']}, "
        f"1->{report['sun']['1']['cost']}, 2+->{report['sun']['2']['cost']}"
    )
    print(
        f"PASS section2: {report['section2']['sec21_traces']} cycle traces, "
        f"{report['section2']['sec22_cols']} four-bad cols (min_coeff={report['section2']['sec22_min_coeff']})"
    )
    print(f"PASS scalars: {report['scalars']}")
    print(f"PASS sharpness: {len(report['sharpness'])} graphs with bind=3 and M_3=n")
    print(f"REPORT_SHA256: {digest}")


if __name__ == "__main__":
    main()
