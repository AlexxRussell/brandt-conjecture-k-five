module
public import BrandtK5.Defs

/-! Kernel-verified exclusion data for induced complementary seven-cycles (anti-C7).
    All 20 rotational masks are verified in the pure-Init Lean 4.37.1 kernel with
    compact exact Nat duals (kernel-decided, no extra axioms or options). -/
@[expose] public section
namespace BrandtK5

def anti7AdjB (i j : Nat) : Bool :=
  let d := (i + 7 - j) % 7
  d == 2 || d == 3 || d == 4 || d == 5

def anti7EdgeMasks : List Nat :=
  [5, 9, 17, 33, 10, 18, 34, 66, 20, 36, 68, 40, 72, 80]

def anti7TriMasks : List Nat :=
  [21, 42, 84, 41, 82, 37, 74]

def A7Mask (i : Nat) : Nat :=
  match i with
  | 0 => 60 | 1 => 120 | 2 => 113 | 3 => 99 | 4 => 71 | 5 => 15 | 6 => 30 | _ => 0

def B7Mask (i : Nat) : Nat :=
  match i with
  | 0 => 27 | 1 => 54 | 2 => 108 | 3 => 89 | 4 => 51 | 5 => 102 | 6 => 77 | _ => 0

def blocked7 (L P : Nat) : Bool :=
  let x := L &&& P
  anti7EdgeMasks.any (fun e => (x &&& e) == e)

def isTF7 (L : Nat) : Bool :=
  !(anti7TriMasks.any (fun t => (L &&& t) == t))

def b7Idx (L : Nat) : Option Nat :=
  if L == 27 then some 0 else if L == 54 then some 1 else if L == 108 then some 2 else if L == 89 then some 3 else if L == 51 then some 4 else if L == 102 then some 5 else if L == 77 then some 6 else none

def allowed7 (mask L : Nat) : Bool :=
  match b7Idx L with
  | none => true
  | some i => ((mask >>> i) &&& 1) == 1

def rot7Mask (r mask : Nat) : Nat :=
  (List.range 7).foldl (fun acc i => if ((mask >>> i) &&& 1) == 1 then acc ||| (1 <<< ((i + r) % 7)) else acc) 0

def bestRot7 (mask : Nat) : Nat :=
  (List.range 7).foldl (fun best r =>
    let cur := rot7Mask r mask
    if cur < best then cur else best) mask

def anti7Reps : List Nat :=
  [0, 1, 3, 5, 7, 9, 11, 13, 15, 19, 21, 23, 27, 29, 31, 43, 47, 55, 63, 127]

def sumList : List Nat → Nat
  | [] => 0
  | x :: r => x + sumList r

def assocSum (xs : List (Nat × Nat)) (k : Nat) : Nat :=
  match xs with
  | [] => 0
  | (a, v) :: r => (if a == k then v else 0) + assocSum r k

def assocTotal (xs : List (Nat × Nat)) : Nat :=
  match xs with
  | [] => 0
  | (_, v) :: r => v + assocTotal r

structure Anti7Cert where
  mask : Nat
  D : Nat
  miss : List (Nat × Nat)
  pairA : List (Nat × Nat)
  pairB : List (Nat × Nat)
  zmiss : List (Nat × Nat)
  zpair : List (Nat × Nat × Nat)
  aux0 : List (Nat × Nat)
  aux1 : List (Nat × Nat)
  aux2 : List (Nat × Nat)
  aux3 : List (Nat × Nat)
  aux4 : List (Nat × Nat)
  aux5 : List (Nat × Nat)
  aux6 : List (Nat × Nat)

def Anti7Cert.auxOf (c : Anti7Cert) (i : Nat) : List (Nat × Nat) :=
  match i with
  | 0 => c.aux0 | 1 => c.aux1 | 2 => c.aux2 | 3 => c.aux3
  | 4 => c.aux4 | 5 => c.aux5 | 6 => c.aux6 | _ => []

def anti7Sval (c : Anti7Cert) : Nat :=
  assocTotal c.miss + assocTotal c.pairA + assocTotal c.pairB +
  assocTotal c.zmiss + sumList (c.zpair.map (·.2.2))

def anti7MainPos (c : Anti7Cert) (L : Nat) : Nat :=
  sumList (c.miss.map (fun p => if ((L >>> p.1) &&& 1) == 0 then 3 * p.2 else 0)) +
  sumList (c.pairA.map (fun p => (if blocked7 L (A7Mask p.1) then 3 * p.2 else 0) + (if L == A7Mask p.1 then p.2 else 0))) +
  sumList (c.pairB.map (fun p => (if blocked7 L (B7Mask p.1) then 3 * p.2 else 0) + (if L == B7Mask p.1 then p.2 else 0))) +
  sumList (c.zmiss.map (fun p => 3 * p.2)) +
  sumList (c.zpair.map (fun t => if blocked7 L (A7Mask t.2.1) then 3 * t.2.2 else 0))

def anti7MainNeg (c : Anti7Cert) (L : Nat) : Nat :=
  assocSum c.aux0 L + assocSum c.aux1 L + assocSum c.aux2 L + assocSum c.aux3 L +
  assocSum c.aux4 L + assocSum c.aux5 L + assocSum c.aux6 L

def anti7AuxPos (c : Anti7Cert) (i L : Nat) : Nat :=
  assocSum (c.auxOf i) L +
  sumList (c.zpair.map (fun t =>
    if t.1 == i then
      let ak := A7Mask t.2.1
      (if !blocked7 L ak && ((L &&& ak &&& B7Mask i) != 0) then 3 * t.2.2 else 0) +
      (if L == ak then t.2.2 else 0)
    else 0))

def anti7AuxNeg (c : Anti7Cert) (i : Nat) : Nat :=
  assocSum c.zmiss i * 3

def checkMainL (c : Anti7Cert) (L : Nat) : Bool :=
  !allowed7 c.mask L || (anti7MainNeg c L + c.D <= anti7MainPos c L)

def checkAuxIL (c : Anti7Cert) (i L : Nat) : Bool :=
  !allowed7 c.mask L || blocked7 L (B7Mask i) || (anti7AuxNeg c i <= anti7AuxPos c i L)

def checkAnti7Row (c : Anti7Cert) (L : Nat) : Bool :=
  checkMainL c L &&
  (if ((c.mask >>> 0) &&& 1) == 1 then checkAuxIL c 0 L else true) &&
  (if ((c.mask >>> 1) &&& 1) == 1 then checkAuxIL c 1 L else true) &&
  (if ((c.mask >>> 2) &&& 1) == 1 then checkAuxIL c 2 L else true) &&
  (if ((c.mask >>> 3) &&& 1) == 1 then checkAuxIL c 3 L else true) &&
  (if ((c.mask >>> 4) &&& 1) == 1 then checkAuxIL c 4 L else true) &&
  (if ((c.mask >>> 5) &&& 1) == 1 then checkAuxIL c 5 L else true) &&
  (if ((c.mask >>> 6) &&& 1) == 1 then checkAuxIL c 6 L else true)

def checkAnti7Budget (c : Anti7Cert) : Bool :=
  let s := anti7Sval c
  (0 < s) && (4 * s <= 3 * c.D)

def checkAnti7 (c : Anti7Cert) : Prop :=
  checkAnti7Budget c = true ∧ ∀ L, isTF7 L = true → L < 128 → checkAnti7Row c L = true

theorem anti7_all_rot_covered : (List.range 128).all (fun m => anti7Reps.contains (bestRot7 m)) = true := by decide
theorem anti7_A7Mask_eq : ∀ i < 7, A7Mask i = (List.range 7).foldl (fun acc j => if anti7AdjB i j then acc ||| (1 <<< j) else acc) 0 := by decide
theorem anti7_B7Mask_eq : ∀ i < 7, B7Mask i = (1 <<< i) ||| (1 <<< ((i + 1) % 7)) ||| (1 <<< ((i + 3) % 7)) ||| (1 <<< ((i + 4) % 7)) := by decide
theorem anti7_b7Idx_spec : ∀ L < 128, (match b7Idx L with | none => ∀ i < 7, B7Mask i ≠ L | some i => i < 7 ∧ B7Mask i = L) := by
  intro L hL
  have h1 : (List.range 128).all (fun x => match b7Idx x with | none => (List.range 7).all (fun i => B7Mask i != x) | some i => (i < 7) && (B7Mask i == x)) = true := by decide
  have hx := List.all_eq_true.mp h1 L (List.mem_range.mpr hL)
  cases hb : b7Idx L with
  | none => intro i hi; simp only [hb, List.all_eq_true, bne_iff_ne] at hx; exact hx i (List.mem_range.mpr hi)
  | some i => simp only [hb, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hx; exact hx

def allTF7List : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 26, 27, 28, 30, 32, 33, 34, 35, 36, 38, 40, 44, 48, 49, 50, 51, 52, 54, 56, 60, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 76, 77, 80, 81, 88, 89, 96, 97, 98, 99, 100, 102, 104, 108, 112, 113, 120]
theorem allTF7_cover : ∀ L, isTF7 L = true → L < 128 → L ∈ allTF7List := by
  intro L h1 h2
  have h := (List.all_eq_true.mp (by decide : (List.range 128).all (fun x => !isTF7 x || allTF7List.contains x) = true)) L (List.mem_range.mpr h2)
  simp only [h1, Bool.not_true, Bool.false_or, List.contains_eq_mem] at h; exact of_decide_eq_true h

private theorem allTF7_split (p : Nat → Bool)
    (h0 : [0, 1, 2, 3, 4, 5].all p = true) (h1 : [6, 7, 8, 9, 10, 11].all p = true) (h2 : [12, 13, 14, 15, 16, 17].all p = true) (h3 : [18, 19, 20, 22, 24, 25].all p = true) (h4 : [26, 27, 28, 30, 32, 33].all p = true) (h5 : [34, 35, 36, 38, 40, 44].all p = true) (h6 : [48, 49, 50, 51, 52, 54].all p = true) (h7 : [56, 60, 64, 65, 66, 67].all p = true) (h8 : [68, 69, 70, 71, 72, 73].all p = true) (h9 : [76, 77, 80, 81, 88, 89].all p = true) (h10 : [96, 97, 98, 99, 100, 102].all p = true) (h11 : [104, 108, 112, 113, 120].all p = true) : ∀ L ∈ allTF7List, p L = true := by
  intro L hL
  have heq : allTF7List = [0, 1, 2, 3, 4, 5] ++ [6, 7, 8, 9, 10, 11] ++ [12, 13, 14, 15, 16, 17] ++ [18, 19, 20, 22, 24, 25] ++ [26, 27, 28, 30, 32, 33] ++ [34, 35, 36, 38, 40, 44] ++ [48, 49, 50, 51, 52, 54] ++ [56, 60, 64, 65, 66, 67] ++ [68, 69, 70, 71, 72, 73] ++ [76, 77, 80, 81, 88, 89] ++ [96, 97, 98, 99, 100, 102] ++ [104, 108, 112, 113, 120] := rfl
  have htot : allTF7List.all p = true := by
    rw [heq]
    simp only [List.all_append, Bool.and_eq_true, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, and_self]
  exact List.all_eq_true.mp htot L hL

def anti7Cert_0 : Anti7Cert :=
  { mask := 0, D := 1000,
    miss := [(0, 67), (1, 67), (2, 67), (3, 67), (4, 67), (5, 67), (6, 67)],
    pairA := [(0, 40), (1, 40), (2, 40), (3, 40), (4, 40), (5, 40), (6, 40)],
    pairB := [],
    zmiss := [],
    zpair := [],
    aux0 := [],
    aux1 := [],
    aux2 := [],
    aux3 := [],
    aux4 := [],
    aux5 := [],
    aux6 := [] }
theorem anti7Cert_0_ok : checkAnti7 anti7Cert_0 := by
  refine ⟨by decide, fun L h1 h2 => allTF7_split (checkAnti7Row anti7Cert_0)
    (by decide : [0, 1, 2, 3, 4, 5].all (checkAnti7Row anti7Cert_0) = true)
    (by decide : [6, 7, 8, 9, 10, 11].all (checkAnti7Row anti7Cert_0) = true)
    (by decide : [12, 13, 14, 15, 16, 17].all (checkAnti7Row anti7Cert_0) = true)
    (by decide : [18, 19, 20, 22, 24, 25].all (checkAnti7Row anti7Cert_0) = true)
    (by decide : [26, 27, 28, 30, 32, 33].all (checkAnti7Row anti7Cert_0) = true)
    (by decide : [34, 35, 36, 38, 40, 44].all (checkAnti7Row anti7Cert_0) = true)
    (by decide : [48, 49, 50, 51, 52, 54].all (checkAnti7Row anti7Cert_0) = true)
    (by decide : [56, 60, 64, 65, 66, 67].all (checkAnti7Row anti7Cert_0) = true)
    (by decide : [68, 69, 70, 71, 72, 73].all (checkAnti7Row anti7Cert_0) = true)
    (by decide : [76, 77, 80, 81, 88, 89].all (checkAnti7Row anti7Cert_0) = true)
    (by decide : [96, 97, 98, 99, 100, 102].all (checkAnti7Row anti7Cert_0) = true)
    (by decide : [104, 108, 112, 113, 120].all (checkAnti7Row anti7Cert_0) = true)
    L (allTF7_cover L h1 h2)⟩

def anti7Cert_1 : Anti7Cert :=
  { mask := 1, D := 10000,
    miss := [(0, 635), (1, 664), (2, 885), (3, 664), (4, 488), (5, 767), (6, 782)],
    pairA := [(0, 370), (1, 409), (2, 237), (3, 398), (4, 532), (5, 311), (6, 354)],
    pairB := [],
    zmiss := [],
    zpair := [],
    aux0 := [],
    aux1 := [],
    aux2 := [],
    aux3 := [],
    aux4 := [],
    aux5 := [],
    aux6 := [] }
theorem anti7Cert_1_ok : checkAnti7 anti7Cert_1 := by
  refine ⟨by decide, fun L h1 h2 => allTF7_split (checkAnti7Row anti7Cert_1)
    (by decide : [0, 1, 2, 3, 4, 5].all (checkAnti7Row anti7Cert_1) = true)
    (by decide : [6, 7, 8, 9, 10, 11].all (checkAnti7Row anti7Cert_1) = true)
    (by decide : [12, 13, 14, 15, 16, 17].all (checkAnti7Row anti7Cert_1) = true)
    (by decide : [18, 19, 20, 22, 24, 25].all (checkAnti7Row anti7Cert_1) = true)
    (by decide : [26, 27, 28, 30, 32, 33].all (checkAnti7Row anti7Cert_1) = true)
    (by decide : [34, 35, 36, 38, 40, 44].all (checkAnti7Row anti7Cert_1) = true)
    (by decide : [48, 49, 50, 51, 52, 54].all (checkAnti7Row anti7Cert_1) = true)
    (by decide : [56, 60, 64, 65, 66, 67].all (checkAnti7Row anti7Cert_1) = true)
    (by decide : [68, 69, 70, 71, 72, 73].all (checkAnti7Row anti7Cert_1) = true)
    (by decide : [76, 77, 80, 81, 88, 89].all (checkAnti7Row anti7Cert_1) = true)
    (by decide : [96, 97, 98, 99, 100, 102].all (checkAnti7Row anti7Cert_1) = true)
    (by decide : [104, 108, 112, 113, 120].all (checkAnti7Row anti7Cert_1) = true)
    L (allTF7_cover L h1 h2)⟩

def anti7Cert_3 : Anti7Cert :=
  { mask := 3, D := 120,
    miss := [(0, 7), (1, 6), (2, 10), (3, 10), (4, 6), (5, 7), (6, 12)],
    pairA := [(0, 3), (2, 2), (3, 3), (4, 2), (5, 5)],
    pairB := [],
    zmiss := [(0, 1), (1, 1)],
    zpair := [(0, 0, 3), (0, 1, 3), (0, 4, 1), (1, 1, 3), (1, 2, 1), (1, 4, 3), (1, 5, 1)],
    aux0 := [(0, 3), (4, 30), (32, 39), (64, 3), (5, 3), (66, 33), (36, 27), (68, 12), (40, 45), (96, 3), (7, 3), (67, 12), (69, 3), (70, 3), (98, 12), (44, 15), (100, 9), (56, 27), (104, 9), (71, 2), (99, 3)],
    aux1 := [(0, 57), (1, 39), (8, 30), (64, 21), (5, 42), (9, 27), (65, 3), (72, 12), (80, 33), (7, 24), (13, 15), (69, 6), (73, 9), (81, 12), (88, 3), (112, 12), (15, 2), (113, 2)],
    aux2 := [],
    aux3 := [],
    aux4 := [],
    aux5 := [],
    aux6 := [] }
theorem anti7Cert_3_ok : checkAnti7 anti7Cert_3 := by
  refine ⟨by decide, fun L h1 h2 => allTF7_split (checkAnti7Row anti7Cert_3)
    (by decide : [0, 1, 2, 3, 4, 5].all (checkAnti7Row anti7Cert_3) = true)
    (by decide : [6, 7, 8, 9, 10, 11].all (checkAnti7Row anti7Cert_3) = true)
    (by decide : [12, 13, 14, 15, 16, 17].all (checkAnti7Row anti7Cert_3) = true)
    (by decide : [18, 19, 20, 22, 24, 25].all (checkAnti7Row anti7Cert_3) = true)
    (by decide : [26, 27, 28, 30, 32, 33].all (checkAnti7Row anti7Cert_3) = true)
    (by decide : [34, 35, 36, 38, 40, 44].all (checkAnti7Row anti7Cert_3) = true)
    (by decide : [48, 49, 50, 51, 52, 54].all (checkAnti7Row anti7Cert_3) = true)
    (by decide : [56, 60, 64, 65, 66, 67].all (checkAnti7Row anti7Cert_3) = true)
    (by decide : [68, 69, 70, 71, 72, 73].all (checkAnti7Row anti7Cert_3) = true)
    (by decide : [76, 77, 80, 81, 88, 89].all (checkAnti7Row anti7Cert_3) = true)
    (by decide : [96, 97, 98, 99, 100, 102].all (checkAnti7Row anti7Cert_3) = true)
    (by decide : [104, 108, 112, 113, 120].all (checkAnti7Row anti7Cert_3) = true)
    L (allTF7_cover L h1 h2)⟩

def anti7Cert_5 : Anti7Cert :=
  { mask := 5, D := 50000,
    miss := [(0, 2300), (1, 2825), (2, 3673), (3, 2825), (4, 3673), (5, 2825), (6, 2300)],
    pairA := [(0, 1382), (4, 687), (6, 1382)],
    pairB := [(0, 722), (2, 722)],
    zmiss := [(0, 1373), (2, 1373)],
    zpair := [(0, 0, 1373), (0, 1, 722), (0, 3, 892), (0, 4, 1373), (2, 2, 2060), (2, 3, 892), (2, 5, 722), (2, 6, 1373)],
    aux0 := [(0, 4119), (4, 4119), (32, 4119), (64, 4119), (5, 1443), (66, 4119), (20, 1953), (36, 4119), (68, 4119), (40, 4119), (96, 4119), (7, 1443), (67, 4119), (69, 1443), (70, 4119), (98, 4119), (28, 1953), (44, 4119), (52, 1953), (100, 4119), (56, 4119), (104, 4119), (71, 2746), (99, 3227), (60, 2746), (108, 4119), (120, 3397)],
    aux1 := [],
    aux2 := [(0, 4119), (1, 4119), (2, 4119), (16, 4119), (3, 4119), (17, 4119), (33, 4119), (10, 4119), (18, 4119), (20, 1953), (80, 1443), (11, 4119), (19, 4119), (35, 4119), (49, 4119), (81, 1443), (97, 4119), (14, 4119), (22, 1953), (26, 4119), (28, 1953), (112, 1443), (15, 3397), (27, 4119), (99, 3227), (113, 2059), (30, 2746)],
    aux3 := [],
    aux4 := [],
    aux5 := [],
    aux6 := [] }
theorem anti7Cert_5_ok : checkAnti7 anti7Cert_5 := by
  refine ⟨by decide, fun L h1 h2 => allTF7_split (checkAnti7Row anti7Cert_5)
    (by decide : [0, 1, 2, 3, 4, 5].all (checkAnti7Row anti7Cert_5) = true)
    (by decide : [6, 7, 8, 9, 10, 11].all (checkAnti7Row anti7Cert_5) = true)
    (by decide : [12, 13, 14, 15, 16, 17].all (checkAnti7Row anti7Cert_5) = true)
    (by decide : [18, 19, 20, 22, 24, 25].all (checkAnti7Row anti7Cert_5) = true)
    (by decide : [26, 27, 28, 30, 32, 33].all (checkAnti7Row anti7Cert_5) = true)
    (by decide : [34, 35, 36, 38, 40, 44].all (checkAnti7Row anti7Cert_5) = true)
    (by decide : [48, 49, 50, 51, 52, 54].all (checkAnti7Row anti7Cert_5) = true)
    (by decide : [56, 60, 64, 65, 66, 67].all (checkAnti7Row anti7Cert_5) = true)
    (by decide : [68, 69, 70, 71, 72, 73].all (checkAnti7Row anti7Cert_5) = true)
    (by decide : [76, 77, 80, 81, 88, 89].all (checkAnti7Row anti7Cert_5) = true)
    (by decide : [96, 97, 98, 99, 100, 102].all (checkAnti7Row anti7Cert_5) = true)
    (by decide : [104, 108, 112, 113, 120].all (checkAnti7Row anti7Cert_5) = true)
    L (allTF7_cover L h1 h2)⟩

def anti7Cert_7 : Anti7Cert :=
  { mask := 7, D := 5000,
    miss := [(0, 210), (1, 217), (2, 340), (3, 241), (4, 340), (5, 221), (6, 202)],
    pairA := [(6, 25)],
    pairB := [],
    zmiss := [(0, 158), (1, 169), (2, 154)],
    zpair := [(0, 0, 171), (0, 1, 148), (0, 3, 48), (0, 4, 110), (1, 1, 164), (1, 2, 64), (1, 4, 59), (1, 5, 148), (2, 2, 98), (2, 3, 140), (2, 5, 154), (2, 6, 154)],
    aux0 := [(0, 474), (4, 474), (32, 474), (64, 474), (5, 330), (33, 144), (34, 144), (66, 474), (20, 30), (36, 474), (68, 474), (40, 474), (96, 474), (7, 330), (35, 144), (67, 474), (69, 330), (97, 144), (38, 144), (70, 474), (98, 474), (28, 30), (44, 474), (52, 30), (100, 474), (56, 474), (104, 474), (71, 364), (99, 426), (60, 303), (108, 474), (120, 326)],
    aux1 := [(0, 507), (1, 507), (8, 507), (64, 507), (5, 507), (9, 507), (17, 15), (33, 15), (65, 507), (10, 330), (66, 63), (68, 63), (40, 315), (72, 507), (80, 507), (7, 507), (11, 330), (67, 63), (13, 507), (69, 507), (25, 15), (73, 507), (49, 15), (81, 507), (97, 15), (14, 330), (70, 63), (76, 63), (56, 315), (88, 507), (104, 315), (112, 507), (15, 359), (71, 448), (113, 443), (120, 343)],
    aux2 := [(0, 462), (1, 462), (2, 462), (16, 462), (3, 462), (17, 462), (33, 462), (10, 462), (18, 462), (34, 168), (66, 168), (80, 42), (11, 462), (19, 462), (35, 462), (67, 168), (49, 462), (81, 42), (97, 462), (14, 462), (26, 462), (50, 168), (98, 168), (112, 42), (15, 308), (27, 462), (99, 322), (113, 364), (30, 308)],
    aux3 := [],
    aux4 := [],
    aux5 := [],
    aux6 := [] }
theorem anti7Cert_7_ok : checkAnti7 anti7Cert_7 := by
  refine ⟨by decide, fun L h1 h2 => allTF7_split (checkAnti7Row anti7Cert_7)
    (by decide : [0, 1, 2, 3, 4, 5].all (checkAnti7Row anti7Cert_7) = true)
    (by decide : [6, 7, 8, 9, 10, 11].all (checkAnti7Row anti7Cert_7) = true)
    (by decide : [12, 13, 14, 15, 16, 17].all (checkAnti7Row anti7Cert_7) = true)
    (by decide : [18, 19, 20, 22, 24, 25].all (checkAnti7Row anti7Cert_7) = true)
    (by decide : [26, 27, 28, 30, 32, 33].all (checkAnti7Row anti7Cert_7) = true)
    (by decide : [34, 35, 36, 38, 40, 44].all (checkAnti7Row anti7Cert_7) = true)
    (by decide : [48, 49, 50, 51, 52, 54].all (checkAnti7Row anti7Cert_7) = true)
    (by decide : [56, 60, 64, 65, 66, 67].all (checkAnti7Row anti7Cert_7) = true)
    (by decide : [68, 69, 70, 71, 72, 73].all (checkAnti7Row anti7Cert_7) = true)
    (by decide : [76, 77, 80, 81, 88, 89].all (checkAnti7Row anti7Cert_7) = true)
    (by decide : [96, 97, 98, 99, 100, 102].all (checkAnti7Row anti7Cert_7) = true)
    (by decide : [104, 108, 112, 113, 120].all (checkAnti7Row anti7Cert_7) = true)
    L (allTF7_cover L h1 h2)⟩

def anti7Cert_9 : Anti7Cert :=
  { mask := 9, D := 10000,
    miss := [(0, 459), (1, 664), (2, 885), (3, 664), (4, 664), (5, 885), (6, 664)],
    pairA := [(0, 522), (1, 427), (2, 237), (3, 380), (4, 380), (5, 237), (6, 427)],
    pairB := [],
    zmiss := [],
    zpair := [],
    aux0 := [],
    aux1 := [],
    aux2 := [],
    aux3 := [],
    aux4 := [],
    aux5 := [],
    aux6 := [] }
theorem anti7Cert_9_ok : checkAnti7 anti7Cert_9 := by
  refine ⟨by decide, fun L h1 h2 => allTF7_split (checkAnti7Row anti7Cert_9)
    (by decide : [0, 1, 2, 3, 4, 5].all (checkAnti7Row anti7Cert_9) = true)
    (by decide : [6, 7, 8, 9, 10, 11].all (checkAnti7Row anti7Cert_9) = true)
    (by decide : [12, 13, 14, 15, 16, 17].all (checkAnti7Row anti7Cert_9) = true)
    (by decide : [18, 19, 20, 22, 24, 25].all (checkAnti7Row anti7Cert_9) = true)
    (by decide : [26, 27, 28, 30, 32, 33].all (checkAnti7Row anti7Cert_9) = true)
    (by decide : [34, 35, 36, 38, 40, 44].all (checkAnti7Row anti7Cert_9) = true)
    (by decide : [48, 49, 50, 51, 52, 54].all (checkAnti7Row anti7Cert_9) = true)
    (by decide : [56, 60, 64, 65, 66, 67].all (checkAnti7Row anti7Cert_9) = true)
    (by decide : [68, 69, 70, 71, 72, 73].all (checkAnti7Row anti7Cert_9) = true)
    (by decide : [76, 77, 80, 81, 88, 89].all (checkAnti7Row anti7Cert_9) = true)
    (by decide : [96, 97, 98, 99, 100, 102].all (checkAnti7Row anti7Cert_9) = true)
    (by decide : [104, 108, 112, 113, 120].all (checkAnti7Row anti7Cert_9) = true)
    L (allTF7_cover L h1 h2)⟩

def anti7Cert_11 : Anti7Cert :=
  { mask := 11, D := 10000,
    miss := [(0, 436), (1, 436), (2, 753), (3, 643), (4, 401), (5, 643), (6, 670)],
    pairA := [(0, 150), (1, 67), (5, 62)],
    pairB := [],
    zmiss := [(0, 168), (1, 375), (3, 291)],
    zpair := [(0, 0, 168), (0, 1, 168), (0, 3, 168), (1, 1, 375), (1, 4, 291), (1, 5, 375), (3, 0, 291), (3, 3, 269), (3, 4, 291)],
    aux0 := [(0, 504), (4, 504), (32, 504), (64, 504), (33, 504), (34, 504), (66, 504), (36, 504), (68, 504), (40, 504), (96, 504), (35, 504), (67, 504), (97, 504), (38, 504), (70, 504), (98, 504), (44, 504), (100, 504), (56, 504), (104, 504), (71, 504), (99, 336), (60, 336), (120, 336)],
    aux1 := [(0, 1125), (1, 1125), (8, 1125), (64, 1125), (5, 1125), (9, 1125), (65, 1125), (10, 252), (40, 1125), (72, 1125), (80, 1125), (7, 1125), (11, 252), (13, 1125), (69, 1125), (73, 1125), (81, 1125), (14, 252), (56, 1125), (88, 1125), (104, 1125), (112, 1125), (15, 750), (71, 834), (89, 1125), (113, 1125), (120, 750)],
    aux2 := [],
    aux3 := [(0, 873), (2, 873), (4, 873), (32, 873), (5, 66), (6, 873), (34, 873), (66, 873), (20, 873), (36, 873), (68, 66), (40, 873), (7, 66), (67, 873), (69, 66), (22, 873), (38, 873), (70, 873), (98, 873), (28, 873), (44, 873), (52, 873), (100, 66), (56, 873), (71, 582), (99, 604), (30, 873), (54, 873), (60, 582)],
    aux4 := [],
    aux5 := [],
    aux6 := [] }
theorem anti7Cert_11_ok : checkAnti7 anti7Cert_11 := by
  refine ⟨by decide, fun L h1 h2 => allTF7_split (checkAnti7Row anti7Cert_11)
    (by decide : [0, 1, 2, 3, 4, 5].all (checkAnti7Row anti7Cert_11) = true)
    (by decide : [6, 7, 8, 9, 10, 11].all (checkAnti7Row anti7Cert_11) = true)
    (by decide : [12, 13, 14, 15, 16, 17].all (checkAnti7Row anti7Cert_11) = true)
    (by decide : [18, 19, 20, 22, 24, 25].all (checkAnti7Row anti7Cert_11) = true)
    (by decide : [26, 27, 28, 30, 32, 33].all (checkAnti7Row anti7Cert_11) = true)
    (by decide : [34, 35, 36, 38, 40, 44].all (checkAnti7Row anti7Cert_11) = true)
    (by decide : [48, 49, 50, 51, 52, 54].all (checkAnti7Row anti7Cert_11) = true)
    (by decide : [56, 60, 64, 65, 66, 67].all (checkAnti7Row anti7Cert_11) = true)
    (by decide : [68, 69, 70, 71, 72, 73].all (checkAnti7Row anti7Cert_11) = true)
    (by decide : [76, 77, 80, 81, 88, 89].all (checkAnti7Row anti7Cert_11) = true)
    (by decide : [96, 97, 98, 99, 100, 102].all (checkAnti7Row anti7Cert_11) = true)
    (by decide : [104, 108, 112, 113, 120].all (checkAnti7Row anti7Cert_11) = true)
    L (allTF7_cover L h1 h2)⟩

def anti7Cert_13 : Anti7Cert :=
  { mask := 13, D := 5000,
    miss := [(0, 218), (1, 335), (2, 322), (3, 201), (4, 322), (5, 377), (6, 218)],
    pairA := [],
    pairB := [],
    zmiss := [(0, 146), (2, 188), (3, 84)],
    zpair := [(0, 0, 146), (0, 3, 62), (0, 4, 146), (2, 2, 218), (2, 3, 146), (2, 6, 188), (3, 0, 159), (3, 3, 84), (3, 4, 73), (3, 6, 117)],
    aux0 := [(0, 438), (4, 438), (32, 438), (64, 438), (5, 252), (66, 438), (20, 438), (36, 438), (68, 438), (40, 438), (96, 438), (7, 252), (67, 438), (69, 252), (70, 438), (98, 438), (28, 438), (44, 438), (52, 438), (100, 438), (56, 438), (104, 438), (71, 292), (99, 376), (60, 292), (108, 438), (120, 438)],
    aux1 := [],
    aux2 := [(0, 564), (1, 564), (2, 564), (16, 564), (3, 564), (17, 564), (33, 564), (10, 564), (18, 564), (20, 564), (80, 126), (11, 564), (19, 564), (35, 564), (49, 564), (81, 126), (97, 564), (14, 564), (22, 564), (26, 564), (28, 564), (112, 126), (15, 564), (27, 564), (99, 418), (113, 346), (30, 376)],
    aux3 := [(0, 252), (2, 252), (4, 252), (32, 252), (33, 33), (6, 252), (34, 252), (66, 252), (20, 252), (36, 252), (35, 33), (67, 252), (97, 33), (22, 252), (38, 252), (70, 252), (98, 252), (28, 252), (52, 252), (71, 179), (99, 168), (30, 135), (60, 93)],
    aux4 := [],
    aux5 := [],
    aux6 := [] }
theorem anti7Cert_13_ok : checkAnti7 anti7Cert_13 := by
  refine ⟨by decide, fun L h1 h2 => allTF7_split (checkAnti7Row anti7Cert_13)
    (by decide : [0, 1, 2, 3, 4, 5].all (checkAnti7Row anti7Cert_13) = true)
    (by decide : [6, 7, 8, 9, 10, 11].all (checkAnti7Row anti7Cert_13) = true)
    (by decide : [12, 13, 14, 15, 16, 17].all (checkAnti7Row anti7Cert_13) = true)
    (by decide : [18, 19, 20, 22, 24, 25].all (checkAnti7Row anti7Cert_13) = true)
    (by decide : [26, 27, 28, 30, 32, 33].all (checkAnti7Row anti7Cert_13) = true)
    (by decide : [34, 35, 36, 38, 40, 44].all (checkAnti7Row anti7Cert_13) = true)
    (by decide : [48, 49, 50, 51, 52, 54].all (checkAnti7Row anti7Cert_13) = true)
    (by decide : [56, 60, 64, 65, 66, 67].all (checkAnti7Row anti7Cert_13) = true)
    (by decide : [68, 69, 70, 71, 72, 73].all (checkAnti7Row anti7Cert_13) = true)
    (by decide : [76, 77, 80, 81, 88, 89].all (checkAnti7Row anti7Cert_13) = true)
    (by decide : [96, 97, 98, 99, 100, 102].all (checkAnti7Row anti7Cert_13) = true)
    (by decide : [104, 108, 112, 113, 120].all (checkAnti7Row anti7Cert_13) = true)
    L (allTF7_cover L h1 h2)⟩

def anti7Cert_15 : Anti7Cert :=
  { mask := 15, D := 2000,
    miss := [(0, 74), (1, 74), (2, 108), (3, 115), (4, 108), (5, 112), (6, 78)],
    pairA := [],
    pairB := [],
    zmiss := [(0, 34), (1, 72), (2, 76), (3, 42)],
    zpair := [(0, 0, 34), (0, 1, 34), (0, 4, 34), (1, 1, 61), (1, 2, 50), (1, 4, 33), (1, 5, 39), (2, 2, 47), (2, 3, 31), (2, 5, 50), (2, 6, 63), (3, 0, 38), (3, 3, 42), (3, 4, 6), (3, 6, 42)],
    aux0 := [(0, 102), (4, 102), (32, 102), (64, 102), (5, 102), (66, 102), (36, 102), (68, 102), (40, 102), (96, 102), (7, 102), (67, 102), (69, 102), (70, 102), (98, 102), (44, 102), (100, 102), (56, 102), (104, 102), (71, 68), (99, 102), (60, 68), (108, 102), (120, 68)],
    aux1 := [(0, 216), (1, 216), (8, 216), (64, 216), (5, 216), (9, 216), (17, 33), (33, 33), (65, 216), (10, 117), (66, 99), (68, 99), (40, 66), (72, 216), (80, 216), (7, 216), (11, 117), (67, 99), (13, 216), (69, 216), (25, 33), (73, 216), (49, 33), (81, 216), (97, 33), (14, 117), (70, 99), (76, 99), (56, 66), (88, 216), (104, 66), (112, 216), (15, 177), (71, 183), (89, 216), (113, 166), (120, 155)],
    aux2 := [(0, 228), (1, 228), (2, 228), (16, 228), (3, 228), (5, 39), (9, 39), (17, 228), (33, 228), (10, 228), (18, 228), (34, 87), (66, 87), (20, 78), (80, 135), (7, 39), (11, 228), (19, 228), (35, 228), (67, 87), (13, 39), (25, 39), (49, 228), (81, 135), (97, 228), (14, 228), (22, 78), (26, 228), (50, 87), (98, 87), (28, 78), (112, 135), (15, 178), (27, 228), (99, 197), (113, 181), (30, 165)],
    aux3 := [(0, 126), (2, 126), (4, 126), (32, 126), (33, 108), (6, 126), (10, 12), (18, 12), (34, 126), (66, 126), (20, 126), (36, 126), (35, 108), (67, 126), (97, 108), (14, 12), (22, 126), (38, 126), (70, 126), (26, 12), (50, 12), (98, 126), (28, 126), (52, 126), (71, 120), (99, 84), (30, 84), (54, 126), (60, 88)],
    aux4 := [],
    aux5 := [],
    aux6 := [] }
theorem anti7Cert_15_ok : checkAnti7 anti7Cert_15 := by
  refine ⟨by decide, fun L h1 h2 => allTF7_split (checkAnti7Row anti7Cert_15)
    (by decide : [0, 1, 2, 3, 4, 5].all (checkAnti7Row anti7Cert_15) = true)
    (by decide : [6, 7, 8, 9, 10, 11].all (checkAnti7Row anti7Cert_15) = true)
    (by decide : [12, 13, 14, 15, 16, 17].all (checkAnti7Row anti7Cert_15) = true)
    (by decide : [18, 19, 20, 22, 24, 25].all (checkAnti7Row anti7Cert_15) = true)
    (by decide : [26, 27, 28, 30, 32, 33].all (checkAnti7Row anti7Cert_15) = true)
    (by decide : [34, 35, 36, 38, 40, 44].all (checkAnti7Row anti7Cert_15) = true)
    (by decide : [48, 49, 50, 51, 52, 54].all (checkAnti7Row anti7Cert_15) = true)
    (by decide : [56, 60, 64, 65, 66, 67].all (checkAnti7Row anti7Cert_15) = true)
    (by decide : [68, 69, 70, 71, 72, 73].all (checkAnti7Row anti7Cert_15) = true)
    (by decide : [76, 77, 80, 81, 88, 89].all (checkAnti7Row anti7Cert_15) = true)
    (by decide : [96, 97, 98, 99, 100, 102].all (checkAnti7Row anti7Cert_15) = true)
    (by decide : [104, 108, 112, 113, 120].all (checkAnti7Row anti7Cert_15) = true)
    L (allTF7_cover L h1 h2)⟩

def anti7Cert_19 : Anti7Cert :=
  { mask := 19, D := 120,
    miss := [(0, 7), (1, 6), (2, 10), (3, 10), (4, 6), (5, 7), (6, 12)],
    pairA := [(0, 3), (1, 4), (2, 2), (4, 4), (5, 5)],
    pairB := [],
    zmiss := [(0, 1), (1, 1)],
    zpair := [(0, 0, 3), (0, 1, 1), (0, 3, 3), (0, 4, 1), (1, 1, 1), (1, 2, 1), (1, 4, 1), (1, 5, 1)],
    aux0 := [(0, 57), (4, 3), (32, 39), (64, 3), (66, 33), (36, 27), (68, 12), (40, 45), (96, 3), (67, 12), (70, 3), (98, 12), (44, 15), (100, 9), (56, 27), (104, 9), (71, 2), (120, 2)],
    aux1 := [(0, 3), (1, 39), (8, 30), (64, 3), (5, 45), (9, 27), (65, 3), (72, 12), (80, 33), (7, 3), (13, 15), (69, 9), (73, 9), (81, 12), (88, 3), (112, 12), (15, 2), (71, 2), (113, 2), (120, 2)],
    aux2 := [],
    aux3 := [],
    aux4 := [(4, 27), (64, 18), (7, 24)],
    aux5 := [],
    aux6 := [] }
theorem anti7Cert_19_ok : checkAnti7 anti7Cert_19 := by
  refine ⟨by decide, fun L h1 h2 => allTF7_split (checkAnti7Row anti7Cert_19)
    (by decide : [0, 1, 2, 3, 4, 5].all (checkAnti7Row anti7Cert_19) = true)
    (by decide : [6, 7, 8, 9, 10, 11].all (checkAnti7Row anti7Cert_19) = true)
    (by decide : [12, 13, 14, 15, 16, 17].all (checkAnti7Row anti7Cert_19) = true)
    (by decide : [18, 19, 20, 22, 24, 25].all (checkAnti7Row anti7Cert_19) = true)
    (by decide : [26, 27, 28, 30, 32, 33].all (checkAnti7Row anti7Cert_19) = true)
    (by decide : [34, 35, 36, 38, 40, 44].all (checkAnti7Row anti7Cert_19) = true)
    (by decide : [48, 49, 50, 51, 52, 54].all (checkAnti7Row anti7Cert_19) = true)
    (by decide : [56, 60, 64, 65, 66, 67].all (checkAnti7Row anti7Cert_19) = true)
    (by decide : [68, 69, 70, 71, 72, 73].all (checkAnti7Row anti7Cert_19) = true)
    (by decide : [76, 77, 80, 81, 88, 89].all (checkAnti7Row anti7Cert_19) = true)
    (by decide : [96, 97, 98, 99, 100, 102].all (checkAnti7Row anti7Cert_19) = true)
    (by decide : [104, 108, 112, 113, 120].all (checkAnti7Row anti7Cert_19) = true)
    L (allTF7_cover L h1 h2)⟩

def anti7Cert_21 : Anti7Cert :=
  { mask := 21, D := 5000,
    miss := [(0, 180), (1, 240), (2, 332), (3, 200), (4, 374), (5, 245), (6, 253)],
    pairA := [(6, 13)],
    pairB := [],
    zmiss := [(0, 151), (2, 228), (4, 116)],
    zpair := [(0, 0, 151), (0, 1, 77), (0, 3, 27), (0, 4, 129), (2, 2, 180), (2, 3, 173), (2, 5, 113), (2, 6, 228), (4, 0, 102), (4, 1, 116), (4, 4, 74), (4, 5, 42)],
    aux0 := [(0, 453), (4, 453), (32, 453), (64, 453), (5, 372), (33, 66), (34, 66), (66, 453), (20, 222), (36, 453), (68, 453), (40, 453), (96, 453), (7, 372), (35, 66), (67, 453), (69, 372), (97, 66), (38, 66), (70, 453), (98, 453), (28, 222), (44, 453), (52, 222), (100, 453), (56, 453), (104, 453), (71, 324), (99, 426), (60, 302), (108, 453), (120, 376)],
    aux1 := [],
    aux2 := [(0, 684), (1, 684), (2, 684), (16, 684), (3, 684), (17, 684), (33, 684), (10, 684), (18, 684), (34, 144), (66, 144), (20, 345), (80, 165), (11, 684), (19, 684), (35, 684), (67, 144), (49, 684), (81, 165), (97, 684), (14, 684), (22, 345), (26, 684), (50, 144), (98, 144), (28, 345), (112, 165), (15, 571), (27, 684), (51, 684), (99, 511), (113, 504), (30, 456)],
    aux3 := [],
    aux4 := [(0, 348), (4, 348), (8, 348), (64, 348), (5, 348), (9, 126), (10, 126), (66, 222), (12, 348), (68, 348), (40, 348), (72, 348), (80, 42), (7, 348), (11, 126), (67, 222), (13, 348), (69, 348), (73, 126), (14, 126), (70, 222), (44, 348), (76, 348), (56, 348), (88, 42), (104, 348), (112, 42), (15, 306), (71, 274), (60, 246), (108, 348), (120, 232)],
    aux5 := [],
    aux6 := [] }
theorem anti7Cert_21_ok : checkAnti7 anti7Cert_21 := by
  refine ⟨by decide, fun L h1 h2 => allTF7_split (checkAnti7Row anti7Cert_21)
    (by decide : [0, 1, 2, 3, 4, 5].all (checkAnti7Row anti7Cert_21) = true)
    (by decide : [6, 7, 8, 9, 10, 11].all (checkAnti7Row anti7Cert_21) = true)
    (by decide : [12, 13, 14, 15, 16, 17].all (checkAnti7Row anti7Cert_21) = true)
    (by decide : [18, 19, 20, 22, 24, 25].all (checkAnti7Row anti7Cert_21) = true)
    (by decide : [26, 27, 28, 30, 32, 33].all (checkAnti7Row anti7Cert_21) = true)
    (by decide : [34, 35, 36, 38, 40, 44].all (checkAnti7Row anti7Cert_21) = true)
    (by decide : [48, 49, 50, 51, 52, 54].all (checkAnti7Row anti7Cert_21) = true)
    (by decide : [56, 60, 64, 65, 66, 67].all (checkAnti7Row anti7Cert_21) = true)
    (by decide : [68, 69, 70, 71, 72, 73].all (checkAnti7Row anti7Cert_21) = true)
    (by decide : [76, 77, 80, 81, 88, 89].all (checkAnti7Row anti7Cert_21) = true)
    (by decide : [96, 97, 98, 99, 100, 102].all (checkAnti7Row anti7Cert_21) = true)
    (by decide : [104, 108, 112, 113, 120].all (checkAnti7Row anti7Cert_21) = true)
    L (allTF7_cover L h1 h2)⟩

def anti7Cert_23 : Anti7Cert :=
  { mask := 23, D := 5000,
    miss := [(0, 184), (1, 228), (2, 336), (3, 250), (4, 336), (5, 236), (6, 209)],
    pairA := [(0, 38)],
    pairB := [],
    zmiss := [(0, 142), (1, 161), (2, 175)],
    zpair := [(0, 0, 142), (0, 1, 142), (0, 3, 55), (0, 4, 87), (1, 1, 134), (1, 2, 85), (1, 4, 71), (1, 5, 161), (2, 2, 117), (2, 3, 116), (2, 5, 132), (2, 6, 200)],
    aux0 := [(0, 426), (4, 426), (32, 426), (64, 426), (5, 261), (33, 165), (34, 165), (66, 426), (36, 426), (68, 426), (40, 426), (96, 426), (7, 261), (35, 165), (67, 426), (69, 261), (97, 165), (38, 165), (70, 426), (98, 426), (44, 426), (100, 426), (56, 426), (104, 426), (71, 339), (99, 371), (60, 284), (108, 426), (120, 284)],
    aux1 := [(0, 483), (1, 483), (8, 483), (64, 483), (5, 483), (9, 483), (17, 81), (33, 81), (65, 483), (10, 270), (40, 228), (72, 483), (80, 483), (7, 483), (11, 270), (13, 483), (69, 483), (25, 81), (73, 483), (49, 81), (81, 483), (97, 81), (14, 270), (56, 228), (88, 483), (104, 228), (112, 483), (15, 322), (71, 412), (113, 398), (120, 349)],
    aux2 := [(0, 525), (1, 525), (2, 525), (16, 525), (3, 525), (17, 525), (33, 525), (10, 525), (18, 525), (34, 174), (66, 174), (20, 129), (80, 177), (11, 525), (19, 525), (35, 525), (67, 174), (49, 525), (81, 177), (97, 525), (14, 525), (22, 129), (26, 525), (50, 174), (98, 174), (28, 129), (112, 177), (15, 393), (27, 525), (51, 525), (99, 409), (113, 408), (30, 325)],
    aux3 := [],
    aux4 := [],
    aux5 := [],
    aux6 := [] }
theorem anti7Cert_23_ok : checkAnti7 anti7Cert_23 := by
  refine ⟨by decide, fun L h1 h2 => allTF7_split (checkAnti7Row anti7Cert_23)
    (by decide : [0, 1, 2, 3, 4, 5].all (checkAnti7Row anti7Cert_23) = true)
    (by decide : [6, 7, 8, 9, 10, 11].all (checkAnti7Row anti7Cert_23) = true)
    (by decide : [12, 13, 14, 15, 16, 17].all (checkAnti7Row anti7Cert_23) = true)
    (by decide : [18, 19, 20, 22, 24, 25].all (checkAnti7Row anti7Cert_23) = true)
    (by decide : [26, 27, 28, 30, 32, 33].all (checkAnti7Row anti7Cert_23) = true)
    (by decide : [34, 35, 36, 38, 40, 44].all (checkAnti7Row anti7Cert_23) = true)
    (by decide : [48, 49, 50, 51, 52, 54].all (checkAnti7Row anti7Cert_23) = true)
    (by decide : [56, 60, 64, 65, 66, 67].all (checkAnti7Row anti7Cert_23) = true)
    (by decide : [68, 69, 70, 71, 72, 73].all (checkAnti7Row anti7Cert_23) = true)
    (by decide : [76, 77, 80, 81, 88, 89].all (checkAnti7Row anti7Cert_23) = true)
    (by decide : [96, 97, 98, 99, 100, 102].all (checkAnti7Row anti7Cert_23) = true)
    (by decide : [104, 108, 112, 113, 120].all (checkAnti7Row anti7Cert_23) = true)
    L (allTF7_cover L h1 h2)⟩

def anti7Cert_27 : Anti7Cert :=
  { mask := 27, D := 10000,
    miss := [(0, 436), (1, 436), (2, 753), (3, 643), (4, 401), (5, 643), (6, 753)],
    pairA := [(1, 150), (3, 62), (5, 62)],
    pairB := [],
    zmiss := [(0, 84), (1, 291), (3, 291), (4, 84)],
    zpair := [(0, 0, 84), (0, 1, 84), (0, 3, 84), (0, 4, 84), (1, 1, 291), (1, 4, 207), (1, 5, 291), (3, 0, 441), (3, 3, 291), (3, 4, 207), (4, 0, 84), (4, 1, 84), (4, 4, 84), (4, 5, 84)],
    aux0 := [(0, 252), (4, 252), (32, 252), (64, 252), (66, 252), (36, 252), (68, 252), (40, 252), (96, 252), (67, 252), (70, 252), (98, 252), (44, 252), (100, 252), (56, 252), (104, 252), (71, 168), (99, 168), (60, 168), (120, 168)],
    aux1 := [(0, 873), (1, 873), (8, 873), (64, 873), (5, 873), (9, 873), (65, 873), (10, 252), (40, 873), (72, 873), (80, 873), (7, 873), (11, 252), (13, 873), (69, 873), (73, 873), (81, 873), (14, 252), (56, 873), (88, 873), (104, 873), (112, 873), (15, 582), (71, 666), (89, 873), (113, 873), (120, 582)],
    aux2 := [],
    aux3 := [(0, 873), (2, 873), (4, 873), (32, 873), (33, 252), (6, 873), (34, 873), (66, 873), (20, 873), (36, 873), (40, 873), (35, 252), (67, 873), (97, 252), (22, 873), (38, 873), (70, 873), (98, 873), (28, 873), (44, 873), (52, 873), (56, 873), (71, 666), (99, 582), (30, 873), (54, 873), (60, 432)],
    aux4 := [(0, 252), (4, 252), (8, 252), (64, 252), (5, 252), (12, 252), (68, 252), (40, 252), (72, 252), (7, 252), (13, 252), (69, 252), (44, 252), (76, 252), (56, 252), (104, 252), (15, 168), (71, 168), (60, 168), (120, 168)],
    aux5 := [],
    aux6 := [] }
theorem anti7Cert_27_ok : checkAnti7 anti7Cert_27 := by
  refine ⟨by decide, fun L h1 h2 => allTF7_split (checkAnti7Row anti7Cert_27)
    (by decide : [0, 1, 2, 3, 4, 5].all (checkAnti7Row anti7Cert_27) = true)
    (by decide : [6, 7, 8, 9, 10, 11].all (checkAnti7Row anti7Cert_27) = true)
    (by decide : [12, 13, 14, 15, 16, 17].all (checkAnti7Row anti7Cert_27) = true)
    (by decide : [18, 19, 20, 22, 24, 25].all (checkAnti7Row anti7Cert_27) = true)
    (by decide : [26, 27, 28, 30, 32, 33].all (checkAnti7Row anti7Cert_27) = true)
    (by decide : [34, 35, 36, 38, 40, 44].all (checkAnti7Row anti7Cert_27) = true)
    (by decide : [48, 49, 50, 51, 52, 54].all (checkAnti7Row anti7Cert_27) = true)
    (by decide : [56, 60, 64, 65, 66, 67].all (checkAnti7Row anti7Cert_27) = true)
    (by decide : [68, 69, 70, 71, 72, 73].all (checkAnti7Row anti7Cert_27) = true)
    (by decide : [76, 77, 80, 81, 88, 89].all (checkAnti7Row anti7Cert_27) = true)
    (by decide : [96, 97, 98, 99, 100, 102].all (checkAnti7Row anti7Cert_27) = true)
    (by decide : [104, 108, 112, 113, 120].all (checkAnti7Row anti7Cert_27) = true)
    L (allTF7_cover L h1 h2)⟩

def anti7Cert_29 : Anti7Cert :=
  { mask := 29, D := 5000,
    miss := [(0, 228), (1, 184), (2, 209), (3, 236), (4, 336), (5, 250), (6, 336)],
    pairA := [(1, 38)],
    pairB := [],
    zmiss := [(2, 175), (3, 161), (4, 142)],
    zpair := [(2, 2, 200), (2, 3, 132), (2, 5, 116), (2, 6, 117), (3, 0, 134), (3, 3, 161), (3, 4, 71), (3, 6, 85), (4, 0, 142), (4, 1, 142), (4, 4, 87), (4, 5, 55)],
    aux0 := [],
    aux1 := [],
    aux2 := [(0, 525), (1, 525), (2, 525), (16, 525), (3, 525), (5, 174), (9, 174), (17, 525), (33, 525), (10, 525), (18, 525), (20, 177), (80, 129), (7, 174), (11, 525), (19, 525), (35, 525), (13, 174), (25, 174), (49, 525), (81, 129), (97, 525), (14, 525), (22, 177), (26, 525), (28, 177), (112, 129), (15, 409), (27, 525), (51, 525), (99, 393), (113, 325), (30, 408)],
    aux3 := [(0, 483), (2, 483), (4, 483), (32, 483), (33, 270), (6, 483), (10, 81), (18, 81), (34, 483), (66, 483), (20, 483), (36, 483), (40, 228), (35, 270), (67, 483), (97, 270), (14, 81), (22, 483), (38, 483), (70, 483), (26, 81), (50, 81), (98, 483), (28, 483), (44, 228), (52, 483), (56, 228), (71, 412), (99, 322), (30, 398), (60, 349)],
    aux4 := [(0, 426), (4, 426), (8, 426), (64, 426), (5, 426), (9, 165), (10, 165), (66, 261), (12, 426), (68, 426), (40, 426), (72, 426), (7, 426), (11, 165), (67, 261), (13, 426), (69, 426), (73, 165), (14, 165), (70, 261), (44, 426), (76, 426), (56, 426), (104, 426), (15, 371), (71, 339), (60, 284), (108, 426), (120, 284)],
    aux5 := [],
    aux6 := [] }
theorem anti7Cert_29_ok : checkAnti7 anti7Cert_29 := by
  refine ⟨by decide, fun L h1 h2 => allTF7_split (checkAnti7Row anti7Cert_29)
    (by decide : [0, 1, 2, 3, 4, 5].all (checkAnti7Row anti7Cert_29) = true)
    (by decide : [6, 7, 8, 9, 10, 11].all (checkAnti7Row anti7Cert_29) = true)
    (by decide : [12, 13, 14, 15, 16, 17].all (checkAnti7Row anti7Cert_29) = true)
    (by decide : [18, 19, 20, 22, 24, 25].all (checkAnti7Row anti7Cert_29) = true)
    (by decide : [26, 27, 28, 30, 32, 33].all (checkAnti7Row anti7Cert_29) = true)
    (by decide : [34, 35, 36, 38, 40, 44].all (checkAnti7Row anti7Cert_29) = true)
    (by decide : [48, 49, 50, 51, 52, 54].all (checkAnti7Row anti7Cert_29) = true)
    (by decide : [56, 60, 64, 65, 66, 67].all (checkAnti7Row anti7Cert_29) = true)
    (by decide : [68, 69, 70, 71, 72, 73].all (checkAnti7Row anti7Cert_29) = true)
    (by decide : [76, 77, 80, 81, 88, 89].all (checkAnti7Row anti7Cert_29) = true)
    (by decide : [96, 97, 98, 99, 100, 102].all (checkAnti7Row anti7Cert_29) = true)
    (by decide : [104, 108, 112, 113, 120].all (checkAnti7Row anti7Cert_29) = true)
    L (allTF7_cover L h1 h2)⟩

def anti7Cert_31 : Anti7Cert :=
  { mask := 31, D := 5000,
    miss := [(0, 187), (1, 196), (2, 207), (3, 230), (4, 326), (5, 230), (6, 294)],
    pairA := [],
    pairB := [],
    zmiss := [(0, 33), (1, 77), (2, 174), (3, 154), (4, 120)],
    zpair := [(0, 0, 33), (0, 1, 20), (0, 4, 33), (1, 1, 64), (1, 2, 77), (1, 4, 29), (1, 5, 77), (2, 2, 123), (2, 3, 142), (2, 5, 102), (2, 6, 113), (3, 0, 131), (3, 3, 120), (3, 4, 35), (3, 6, 51), (4, 0, 120), (4, 1, 120), (4, 4, 67), (4, 5, 53)],
    aux0 := [(0, 99), (4, 99), (32, 99), (64, 99), (5, 99), (66, 99), (20, 39), (36, 99), (68, 99), (40, 99), (96, 99), (7, 99), (67, 99), (69, 99), (70, 99), (98, 99), (28, 39), (44, 99), (52, 39), (100, 99), (56, 99), (104, 99), (71, 66), (99, 99), (60, 66), (108, 99), (120, 79)],
    aux1 := [(0, 231), (1, 231), (8, 231), (64, 231), (5, 231), (9, 231), (17, 39), (33, 39), (65, 231), (10, 144), (72, 231), (80, 231), (7, 231), (11, 144), (13, 231), (69, 231), (25, 39), (73, 231), (49, 39), (81, 231), (97, 39), (14, 144), (88, 231), (112, 231), (15, 154), (71, 202), (89, 231), (113, 154), (120, 167)],
    aux2 := [(0, 522), (1, 522), (2, 522), (16, 522), (3, 522), (5, 183), (9, 183), (17, 522), (33, 522), (10, 522), (18, 522), (34, 153), (66, 153), (20, 216), (80, 96), (7, 183), (11, 522), (19, 522), (35, 522), (67, 153), (13, 183), (25, 183), (49, 522), (81, 96), (97, 522), (14, 522), (22, 216), (26, 522), (50, 153), (98, 153), (28, 216), (112, 96), (15, 420), (27, 522), (51, 522), (99, 380), (113, 399), (30, 409)],
    aux3 := [(0, 462), (2, 462), (4, 462), (32, 462), (5, 102), (33, 357), (6, 462), (10, 69), (18, 69), (34, 462), (66, 462), (20, 462), (36, 462), (68, 102), (40, 309), (7, 102), (35, 357), (67, 462), (69, 102), (97, 357), (14, 69), (22, 462), (38, 462), (70, 462), (26, 69), (50, 69), (98, 462), (28, 462), (44, 309), (52, 462), (100, 102), (56, 309), (71, 427), (99, 342), (30, 411), (54, 462), (60, 331)],
    aux4 := [(0, 360), (4, 360), (8, 360), (64, 360), (5, 360), (9, 159), (10, 159), (66, 201), (12, 360), (68, 360), (40, 360), (72, 360), (7, 360), (11, 159), (67, 201), (13, 360), (69, 360), (73, 159), (14, 159), (70, 201), (44, 360), (76, 360), (56, 360), (104, 360), (15, 307), (71, 293), (60, 240), (108, 360), (120, 240)],
    aux5 := [],
    aux6 := [] }
theorem anti7Cert_31_ok : checkAnti7 anti7Cert_31 := by
  refine ⟨by decide, fun L h1 h2 => allTF7_split (checkAnti7Row anti7Cert_31)
    (by decide : [0, 1, 2, 3, 4, 5].all (checkAnti7Row anti7Cert_31) = true)
    (by decide : [6, 7, 8, 9, 10, 11].all (checkAnti7Row anti7Cert_31) = true)
    (by decide : [12, 13, 14, 15, 16, 17].all (checkAnti7Row anti7Cert_31) = true)
    (by decide : [18, 19, 20, 22, 24, 25].all (checkAnti7Row anti7Cert_31) = true)
    (by decide : [26, 27, 28, 30, 32, 33].all (checkAnti7Row anti7Cert_31) = true)
    (by decide : [34, 35, 36, 38, 40, 44].all (checkAnti7Row anti7Cert_31) = true)
    (by decide : [48, 49, 50, 51, 52, 54].all (checkAnti7Row anti7Cert_31) = true)
    (by decide : [56, 60, 64, 65, 66, 67].all (checkAnti7Row anti7Cert_31) = true)
    (by decide : [68, 69, 70, 71, 72, 73].all (checkAnti7Row anti7Cert_31) = true)
    (by decide : [76, 77, 80, 81, 88, 89].all (checkAnti7Row anti7Cert_31) = true)
    (by decide : [96, 97, 98, 99, 100, 102].all (checkAnti7Row anti7Cert_31) = true)
    (by decide : [104, 108, 112, 113, 120].all (checkAnti7Row anti7Cert_31) = true)
    L (allTF7_cover L h1 h2)⟩

def anti7Cert_43 : Anti7Cert :=
  { mask := 43, D := 5000,
    miss := [(0, 356), (1, 259), (2, 196), (3, 196), (4, 259), (5, 356), (6, 175)],
    pairA := [(2, 1)],
    pairB := [],
    zmiss := [(0, 84), (1, 84), (3, 160), (5, 160)],
    zpair := [(0, 0, 54), (0, 1, 70), (0, 3, 85), (0, 4, 84), (1, 1, 84), (1, 2, 84), (1, 4, 70), (1, 5, 84), (3, 0, 128), (3, 3, 160), (3, 4, 52), (3, 6, 54), (5, 1, 52), (5, 2, 160), (5, 5, 98), (5, 6, 136)],
    aux0 := [(0, 252), (4, 252), (32, 252), (64, 252), (66, 252), (20, 42), (36, 252), (68, 252), (40, 252), (72, 90), (80, 90), (96, 252), (67, 252), (70, 252), (98, 252), (28, 42), (44, 252), (76, 90), (52, 42), (100, 252), (56, 252), (88, 90), (104, 252), (112, 90), (71, 168), (99, 167), (102, 252), (60, 198), (120, 182)],
    aux1 := [(0, 252), (1, 252), (8, 252), (64, 252), (5, 252), (9, 252), (65, 252), (10, 42), (72, 252), (80, 252), (7, 252), (11, 42), (13, 252), (69, 252), (73, 252), (81, 252), (14, 42), (88, 252), (112, 252), (15, 168), (71, 182), (89, 252), (113, 168), (120, 168)],
    aux2 := [],
    aux3 := [(0, 480), (2, 480), (4, 480), (32, 480), (33, 324), (6, 480), (10, 96), (18, 96), (34, 480), (66, 480), (20, 480), (36, 480), (40, 318), (35, 324), (67, 480), (97, 324), (14, 96), (22, 480), (38, 480), (70, 480), (26, 96), (50, 96), (98, 480), (28, 480), (44, 318), (52, 480), (56, 318), (71, 428), (99, 320), (30, 426), (54, 480), (102, 480), (60, 352)],
    aux4 := [],
    aux5 := [(0, 480), (1, 480), (8, 480), (16, 480), (5, 72), (9, 480), (17, 480), (33, 324), (10, 480), (18, 186), (20, 186), (24, 480), (80, 480), (7, 72), (11, 480), (19, 186), (13, 72), (25, 480), (49, 324), (81, 480), (97, 324), (14, 480), (22, 186), (26, 480), (28, 186), (88, 480), (112, 480), (15, 382), (27, 480), (89, 480), (113, 320), (30, 344), (120, 428)],
    aux6 := [] }
theorem anti7Cert_43_ok : checkAnti7 anti7Cert_43 := by
  refine ⟨by decide, fun L h1 h2 => allTF7_split (checkAnti7Row anti7Cert_43)
    (by decide : [0, 1, 2, 3, 4, 5].all (checkAnti7Row anti7Cert_43) = true)
    (by decide : [6, 7, 8, 9, 10, 11].all (checkAnti7Row anti7Cert_43) = true)
    (by decide : [12, 13, 14, 15, 16, 17].all (checkAnti7Row anti7Cert_43) = true)
    (by decide : [18, 19, 20, 22, 24, 25].all (checkAnti7Row anti7Cert_43) = true)
    (by decide : [26, 27, 28, 30, 32, 33].all (checkAnti7Row anti7Cert_43) = true)
    (by decide : [34, 35, 36, 38, 40, 44].all (checkAnti7Row anti7Cert_43) = true)
    (by decide : [48, 49, 50, 51, 52, 54].all (checkAnti7Row anti7Cert_43) = true)
    (by decide : [56, 60, 64, 65, 66, 67].all (checkAnti7Row anti7Cert_43) = true)
    (by decide : [68, 69, 70, 71, 72, 73].all (checkAnti7Row anti7Cert_43) = true)
    (by decide : [76, 77, 80, 81, 88, 89].all (checkAnti7Row anti7Cert_43) = true)
    (by decide : [96, 97, 98, 99, 100, 102].all (checkAnti7Row anti7Cert_43) = true)
    (by decide : [104, 108, 112, 113, 120].all (checkAnti7Row anti7Cert_43) = true)
    L (allTF7_cover L h1 h2)⟩

def anti7Cert_47 : Anti7Cert :=
  { mask := 47, D := 2000,
    miss := [(0, 77), (1, 79), (2, 106), (3, 112), (4, 112), (5, 112), (6, 71)],
    pairA := [],
    pairB := [],
    zmiss := [(0, 41), (1, 76), (2, 68), (3, 39)],
    zpair := [(0, 0, 36), (0, 1, 41), (0, 4, 41), (1, 1, 62), (1, 2, 53), (1, 4, 39), (1, 5, 47), (2, 2, 37), (2, 3, 32), (2, 5, 42), (2, 6, 58), (3, 0, 39), (3, 3, 39), (3, 6, 39)],
    aux0 := [(0, 123), (4, 123), (32, 123), (64, 123), (5, 123), (66, 123), (36, 123), (68, 123), (40, 123), (72, 15), (80, 15), (96, 123), (7, 123), (67, 123), (69, 123), (70, 123), (98, 123), (44, 123), (76, 15), (100, 123), (56, 123), (88, 15), (104, 123), (112, 15), (71, 82), (99, 123), (102, 123), (60, 87), (108, 123), (120, 82)],
    aux1 := [(0, 228), (1, 228), (8, 228), (64, 228), (5, 228), (9, 228), (17, 42), (33, 42), (65, 228), (10, 111), (66, 87), (68, 87), (40, 69), (72, 228), (80, 228), (7, 228), (11, 111), (67, 87), (13, 228), (69, 228), (25, 42), (73, 228), (49, 42), (81, 228), (97, 42), (14, 111), (70, 87), (76, 87), (56, 69), (88, 228), (104, 69), (112, 228), (15, 181), (71, 189), (89, 228), (113, 175), (120, 166)],
    aux2 := [(0, 204), (1, 204), (2, 204), (16, 204), (3, 204), (5, 30), (9, 30), (17, 204), (33, 204), (10, 204), (18, 204), (34, 93), (66, 93), (20, 78), (80, 108), (7, 30), (11, 204), (19, 204), (35, 204), (67, 93), (13, 30), (25, 30), (49, 204), (81, 108), (97, 204), (14, 204), (22, 78), (26, 204), (50, 93), (98, 93), (28, 78), (112, 108), (15, 162), (27, 204), (99, 172), (113, 167), (30, 146)],
    aux3 := [(0, 117), (2, 117), (4, 117), (32, 117), (33, 117), (6, 117), (34, 117), (66, 117), (20, 117), (36, 117), (35, 117), (67, 117), (97, 117), (22, 117), (38, 117), (70, 117), (98, 117), (28, 117), (52, 117), (71, 117), (99, 78), (30, 78), (54, 117), (102, 117), (60, 78)],
    aux4 := [],
    aux5 := [],
    aux6 := [] }
theorem anti7Cert_47_ok : checkAnti7 anti7Cert_47 := by
  refine ⟨by decide, fun L h1 h2 => allTF7_split (checkAnti7Row anti7Cert_47)
    (by decide : [0, 1, 2, 3, 4, 5].all (checkAnti7Row anti7Cert_47) = true)
    (by decide : [6, 7, 8, 9, 10, 11].all (checkAnti7Row anti7Cert_47) = true)
    (by decide : [12, 13, 14, 15, 16, 17].all (checkAnti7Row anti7Cert_47) = true)
    (by decide : [18, 19, 20, 22, 24, 25].all (checkAnti7Row anti7Cert_47) = true)
    (by decide : [26, 27, 28, 30, 32, 33].all (checkAnti7Row anti7Cert_47) = true)
    (by decide : [34, 35, 36, 38, 40, 44].all (checkAnti7Row anti7Cert_47) = true)
    (by decide : [48, 49, 50, 51, 52, 54].all (checkAnti7Row anti7Cert_47) = true)
    (by decide : [56, 60, 64, 65, 66, 67].all (checkAnti7Row anti7Cert_47) = true)
    (by decide : [68, 69, 70, 71, 72, 73].all (checkAnti7Row anti7Cert_47) = true)
    (by decide : [76, 77, 80, 81, 88, 89].all (checkAnti7Row anti7Cert_47) = true)
    (by decide : [96, 97, 98, 99, 100, 102].all (checkAnti7Row anti7Cert_47) = true)
    (by decide : [104, 108, 112, 113, 120].all (checkAnti7Row anti7Cert_47) = true)
    L (allTF7_cover L h1 h2)⟩

def anti7Cert_55 : Anti7Cert :=
  { mask := 55, D := 5000,
    miss := [(0, 221), (1, 196), (2, 342), (3, 248), (4, 342), (5, 196), (6, 221)],
    pairA := [(0, 5), (6, 5)],
    pairB := [],
    zmiss := [(0, 173), (1, 148), (2, 173)],
    zpair := [(0, 0, 173), (0, 1, 167), (0, 3, 141), (0, 4, 123), (1, 1, 130), (1, 2, 42), (1, 4, 42), (1, 5, 130), (2, 2, 123), (2, 3, 55), (2, 5, 167), (2, 6, 173)],
    aux0 := [(0, 519), (4, 519), (32, 519), (64, 519), (5, 96), (33, 150), (34, 150), (66, 519), (20, 18), (36, 519), (68, 519), (40, 519), (96, 519), (7, 96), (35, 150), (67, 519), (69, 96), (97, 150), (38, 150), (70, 519), (98, 519), (28, 18), (44, 519), (52, 18), (100, 519), (56, 519), (104, 519), (71, 396), (99, 378), (102, 519), (60, 346), (108, 519), (120, 352)],
    aux1 := [(0, 444), (1, 444), (8, 444), (64, 444), (5, 444), (9, 444), (17, 54), (33, 54), (65, 444), (10, 318), (66, 54), (68, 54), (40, 318), (72, 444), (80, 444), (7, 444), (11, 318), (67, 54), (13, 444), (69, 444), (25, 54), (73, 444), (49, 54), (81, 444), (97, 54), (14, 318), (70, 54), (76, 54), (56, 318), (88, 444), (104, 318), (112, 444), (15, 314), (71, 402), (113, 402), (120, 314)],
    aux2 := [(0, 519), (1, 519), (2, 519), (16, 519), (3, 519), (17, 519), (33, 519), (10, 519), (18, 519), (34, 150), (66, 150), (20, 18), (80, 354), (11, 519), (19, 519), (35, 519), (67, 150), (49, 519), (81, 354), (97, 519), (14, 519), (22, 18), (26, 519), (50, 150), (98, 150), (28, 18), (112, 354), (15, 352), (27, 519), (51, 519), (99, 464), (113, 396), (30, 346)],
    aux3 := [],
    aux4 := [],
    aux5 := [],
    aux6 := [] }
theorem anti7Cert_55_ok : checkAnti7 anti7Cert_55 := by
  refine ⟨by decide, fun L h1 h2 => allTF7_split (checkAnti7Row anti7Cert_55)
    (by decide : [0, 1, 2, 3, 4, 5].all (checkAnti7Row anti7Cert_55) = true)
    (by decide : [6, 7, 8, 9, 10, 11].all (checkAnti7Row anti7Cert_55) = true)
    (by decide : [12, 13, 14, 15, 16, 17].all (checkAnti7Row anti7Cert_55) = true)
    (by decide : [18, 19, 20, 22, 24, 25].all (checkAnti7Row anti7Cert_55) = true)
    (by decide : [26, 27, 28, 30, 32, 33].all (checkAnti7Row anti7Cert_55) = true)
    (by decide : [34, 35, 36, 38, 40, 44].all (checkAnti7Row anti7Cert_55) = true)
    (by decide : [48, 49, 50, 51, 52, 54].all (checkAnti7Row anti7Cert_55) = true)
    (by decide : [56, 60, 64, 65, 66, 67].all (checkAnti7Row anti7Cert_55) = true)
    (by decide : [68, 69, 70, 71, 72, 73].all (checkAnti7Row anti7Cert_55) = true)
    (by decide : [76, 77, 80, 81, 88, 89].all (checkAnti7Row anti7Cert_55) = true)
    (by decide : [96, 97, 98, 99, 100, 102].all (checkAnti7Row anti7Cert_55) = true)
    (by decide : [104, 108, 112, 113, 120].all (checkAnti7Row anti7Cert_55) = true)
    L (allTF7_cover L h1 h2)⟩

def anti7Cert_63 : Anti7Cert :=
  { mask := 63, D := 5000,
    miss := [(0, 242), (1, 208), (2, 241), (3, 216), (4, 276), (5, 280), (6, 207)],
    pairA := [],
    pairB := [],
    zmiss := [(0, 70), (1, 108), (2, 106), (3, 108), (4, 101), (5, 65)],
    zpair := [(0, 0, 70), (0, 1, 70), (0, 3, 38), (0, 4, 70), (1, 1, 108), (1, 2, 11), (1, 4, 29), (1, 5, 108), (2, 2, 106), (2, 3, 40), (2, 5, 42), (2, 6, 83), (3, 0, 49), (3, 3, 108), (3, 4, 38), (3, 6, 108), (4, 0, 64), (4, 1, 76), (4, 4, 101), (4, 5, 13), (5, 1, 47), (5, 2, 65), (5, 5, 65)],
    aux0 := [(0, 210), (4, 210), (32, 210), (64, 210), (5, 96), (66, 210), (36, 210), (68, 210), (40, 210), (96, 210), (7, 96), (67, 210), (69, 96), (70, 210), (98, 210), (44, 210), (100, 210), (56, 210), (104, 210), (71, 140), (99, 172), (102, 210), (60, 140), (108, 210), (120, 140)],
    aux1 := [(0, 324), (1, 324), (8, 324), (64, 324), (5, 324), (9, 324), (65, 324), (10, 237), (40, 291), (72, 324), (80, 324), (7, 324), (11, 237), (13, 324), (69, 324), (73, 324), (81, 324), (14, 237), (56, 291), (88, 324), (104, 291), (112, 324), (15, 216), (71, 295), (89, 324), (113, 313), (120, 216)],
    aux2 := [(0, 318), (1, 318), (2, 318), (16, 318), (3, 318), (5, 69), (9, 69), (17, 318), (33, 318), (10, 318), (18, 318), (20, 192), (80, 198), (7, 69), (11, 318), (19, 318), (35, 318), (13, 69), (25, 69), (49, 318), (81, 198), (97, 318), (14, 318), (22, 192), (26, 318), (28, 192), (112, 198), (15, 276), (27, 318), (51, 318), (99, 278), (113, 212), (30, 235)],
    aux3 := [(0, 324), (2, 324), (4, 324), (32, 324), (33, 210), (6, 324), (10, 177), (18, 177), (34, 324), (66, 324), (20, 324), (36, 324), (35, 210), (67, 324), (97, 210), (14, 177), (22, 324), (38, 324), (70, 324), (26, 177), (50, 177), (98, 324), (28, 324), (52, 324), (71, 286), (99, 216), (30, 216), (54, 324), (102, 324), (60, 275)],
    aux4 := [(0, 303), (4, 303), (8, 303), (64, 303), (5, 303), (66, 264), (12, 303), (20, 75), (36, 75), (68, 303), (40, 303), (72, 303), (80, 111), (7, 303), (67, 264), (13, 303), (69, 303), (70, 264), (28, 75), (44, 303), (76, 303), (52, 75), (100, 75), (56, 303), (88, 111), (104, 303), (112, 111), (15, 290), (71, 202), (60, 239), (108, 303), (120, 227)],
    aux5 := [(0, 195), (1, 195), (8, 195), (16, 195), (5, 195), (9, 195), (17, 195), (33, 54), (10, 195), (24, 195), (80, 195), (7, 195), (11, 195), (13, 195), (25, 195), (49, 54), (81, 195), (97, 54), (14, 195), (26, 195), (88, 195), (112, 195), (15, 130), (27, 195), (89, 195), (113, 130), (30, 195), (120, 148)],
    aux6 := [] }
theorem anti7Cert_63_ok : checkAnti7 anti7Cert_63 := by
  refine ⟨by decide, fun L h1 h2 => allTF7_split (checkAnti7Row anti7Cert_63)
    (by decide : [0, 1, 2, 3, 4, 5].all (checkAnti7Row anti7Cert_63) = true)
    (by decide : [6, 7, 8, 9, 10, 11].all (checkAnti7Row anti7Cert_63) = true)
    (by decide : [12, 13, 14, 15, 16, 17].all (checkAnti7Row anti7Cert_63) = true)
    (by decide : [18, 19, 20, 22, 24, 25].all (checkAnti7Row anti7Cert_63) = true)
    (by decide : [26, 27, 28, 30, 32, 33].all (checkAnti7Row anti7Cert_63) = true)
    (by decide : [34, 35, 36, 38, 40, 44].all (checkAnti7Row anti7Cert_63) = true)
    (by decide : [48, 49, 50, 51, 52, 54].all (checkAnti7Row anti7Cert_63) = true)
    (by decide : [56, 60, 64, 65, 66, 67].all (checkAnti7Row anti7Cert_63) = true)
    (by decide : [68, 69, 70, 71, 72, 73].all (checkAnti7Row anti7Cert_63) = true)
    (by decide : [76, 77, 80, 81, 88, 89].all (checkAnti7Row anti7Cert_63) = true)
    (by decide : [96, 97, 98, 99, 100, 102].all (checkAnti7Row anti7Cert_63) = true)
    (by decide : [104, 108, 112, 113, 120].all (checkAnti7Row anti7Cert_63) = true)
    L (allTF7_cover L h1 h2)⟩

def anti7Cert_127 : Anti7Cert :=
  { mask := 127, D := 5000,
    miss := [(0, 280), (1, 202), (2, 311), (3, 245), (4, 220), (5, 203), (6, 208)],
    pairA := [],
    pairB := [],
    zmiss := [(0, 146), (1, 69), (2, 75), (3, 44), (5, 91), (6, 133)],
    zpair := [(0, 0, 120), (0, 1, 75), (0, 3, 102), (0, 4, 106), (1, 1, 69), (1, 4, 69), (1, 5, 31), (2, 2, 75), (2, 3, 11), (2, 5, 60), (2, 6, 75), (3, 0, 44), (3, 3, 44), (3, 6, 9), (5, 1, 59), (5, 2, 69), (5, 5, 91), (5, 6, 85), (6, 0, 19), (6, 2, 31), (6, 3, 133), (6, 6, 133)],
    aux0 := [(0, 438), (4, 438), (32, 438), (64, 438), (5, 132), (33, 120), (34, 120), (66, 438), (20, 213), (36, 438), (68, 438), (40, 438), (72, 78), (80, 78), (96, 438), (7, 132), (35, 120), (67, 438), (69, 132), (97, 120), (38, 120), (70, 438), (98, 438), (28, 213), (44, 438), (76, 78), (52, 213), (100, 438), (56, 438), (88, 78), (104, 438), (112, 78), (71, 332), (99, 336), (102, 438), (60, 318), (108, 438), (120, 363)],
    aux1 := [(0, 207), (1, 207), (8, 207), (64, 207), (5, 207), (9, 207), (65, 207), (66, 114), (68, 114), (40, 207), (72, 207), (80, 207), (7, 207), (67, 114), (13, 207), (69, 207), (73, 207), (81, 207), (70, 114), (76, 114), (56, 207), (88, 207), (104, 207), (112, 207), (15, 176), (71, 138), (77, 207), (89, 207), (113, 207), (120, 138)],
    aux2 := [(0, 225), (1, 225), (2, 225), (16, 225), (3, 225), (17, 225), (33, 225), (10, 225), (18, 225), (20, 45), (80, 192), (11, 225), (19, 225), (35, 225), (49, 225), (81, 192), (97, 225), (14, 225), (22, 45), (26, 225), (28, 45), (112, 192), (15, 165), (27, 225), (51, 225), (99, 214), (113, 150), (30, 150)],
    aux3 := [(0, 132), (2, 132), (4, 132), (32, 132), (33, 132), (6, 132), (34, 132), (66, 132), (20, 132), (36, 132), (40, 105), (35, 132), (67, 132), (97, 132), (22, 132), (38, 132), (70, 132), (98, 132), (28, 132), (44, 105), (52, 132), (56, 105), (71, 132), (99, 88), (30, 123), (54, 132), (102, 132), (60, 88)],
    aux4 := [],
    aux5 := [(0, 273), (1, 273), (8, 273), (16, 273), (5, 18), (9, 273), (17, 273), (33, 96), (10, 273), (24, 273), (40, 66), (72, 66), (80, 273), (7, 18), (11, 273), (13, 18), (25, 273), (73, 66), (49, 96), (81, 273), (97, 96), (14, 273), (26, 273), (56, 66), (88, 273), (104, 66), (112, 273), (15, 182), (27, 273), (89, 273), (113, 204), (30, 188), (120, 214)],
    aux6 := [(0, 399), (2, 399), (16, 399), (32, 399), (33, 399), (10, 342), (18, 399), (34, 399), (66, 306), (20, 399), (48, 399), (35, 399), (67, 306), (49, 399), (97, 399), (14, 342), (22, 399), (26, 342), (50, 399), (98, 306), (28, 399), (52, 399), (51, 399), (99, 266), (113, 368), (30, 266), (54, 399), (60, 380)] }
theorem anti7Cert_127_ok : checkAnti7 anti7Cert_127 := by
  refine ⟨by decide, fun L h1 h2 => allTF7_split (checkAnti7Row anti7Cert_127)
    (by decide : [0, 1, 2, 3, 4, 5].all (checkAnti7Row anti7Cert_127) = true)
    (by decide : [6, 7, 8, 9, 10, 11].all (checkAnti7Row anti7Cert_127) = true)
    (by decide : [12, 13, 14, 15, 16, 17].all (checkAnti7Row anti7Cert_127) = true)
    (by decide : [18, 19, 20, 22, 24, 25].all (checkAnti7Row anti7Cert_127) = true)
    (by decide : [26, 27, 28, 30, 32, 33].all (checkAnti7Row anti7Cert_127) = true)
    (by decide : [34, 35, 36, 38, 40, 44].all (checkAnti7Row anti7Cert_127) = true)
    (by decide : [48, 49, 50, 51, 52, 54].all (checkAnti7Row anti7Cert_127) = true)
    (by decide : [56, 60, 64, 65, 66, 67].all (checkAnti7Row anti7Cert_127) = true)
    (by decide : [68, 69, 70, 71, 72, 73].all (checkAnti7Row anti7Cert_127) = true)
    (by decide : [76, 77, 80, 81, 88, 89].all (checkAnti7Row anti7Cert_127) = true)
    (by decide : [96, 97, 98, 99, 100, 102].all (checkAnti7Row anti7Cert_127) = true)
    (by decide : [104, 108, 112, 113, 120].all (checkAnti7Row anti7Cert_127) = true)
    L (allTF7_cover L h1 h2)⟩

def lookupAnti7Cert (m : Nat) : Anti7Cert :=
  match m with
  | 0 => anti7Cert_0
  | 1 => anti7Cert_1
  | 3 => anti7Cert_3
  | 5 => anti7Cert_5
  | 7 => anti7Cert_7
  | 9 => anti7Cert_9
  | 11 => anti7Cert_11
  | 13 => anti7Cert_13
  | 15 => anti7Cert_15
  | 19 => anti7Cert_19
  | 21 => anti7Cert_21
  | 23 => anti7Cert_23
  | 27 => anti7Cert_27
  | 29 => anti7Cert_29
  | 31 => anti7Cert_31
  | 43 => anti7Cert_43
  | 47 => anti7Cert_47
  | 55 => anti7Cert_55
  | 63 => anti7Cert_63
  | 127 => anti7Cert_127
  | _ => anti7Cert_0

def anti7CertIdxOk (c : Anti7Cert) : Bool :=
  c.miss.all (fun p => p.1 < 7) &&
  c.pairA.all (fun p => p.1 < 7) &&
  c.pairB.all (fun p => p.1 < 7 && (((c.mask >>> p.1) &&& 1) == 1)) &&
  c.zmiss.all (fun p => p.1 < 7 && (((c.mask >>> p.1) &&& 1) == 1)) &&
  c.zpair.all (fun t => t.1 < 7 && t.2.1 < 7 && (((c.mask >>> t.1) &&& 1) == 1) && (((B7Mask t.1 >>> t.2.1) &&& 1) == 1))

theorem anti7_lookup_idx_ok : anti7Reps.all (fun m => anti7CertIdxOk (lookupAnti7Cert m)) = true := by decide

theorem lookupAnti7Cert_ok (m : Nat) (hm : m ∈ anti7Reps) :
    (lookupAnti7Cert m).mask = m ∧ checkAnti7 (lookupAnti7Cert m) ∧ anti7CertIdxOk (lookupAnti7Cert m) = true := by
  have hidx := List.all_eq_true.mp anti7_lookup_idx_ok m hm
  simp only [anti7Reps, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨rfl, anti7Cert_0_ok, hidx⟩
  · exact ⟨rfl, anti7Cert_1_ok, hidx⟩
  · exact ⟨rfl, anti7Cert_3_ok, hidx⟩
  · exact ⟨rfl, anti7Cert_5_ok, hidx⟩
  · exact ⟨rfl, anti7Cert_7_ok, hidx⟩
  · exact ⟨rfl, anti7Cert_9_ok, hidx⟩
  · exact ⟨rfl, anti7Cert_11_ok, hidx⟩
  · exact ⟨rfl, anti7Cert_13_ok, hidx⟩
  · exact ⟨rfl, anti7Cert_15_ok, hidx⟩
  · exact ⟨rfl, anti7Cert_19_ok, hidx⟩
  · exact ⟨rfl, anti7Cert_21_ok, hidx⟩
  · exact ⟨rfl, anti7Cert_23_ok, hidx⟩
  · exact ⟨rfl, anti7Cert_27_ok, hidx⟩
  · exact ⟨rfl, anti7Cert_29_ok, hidx⟩
  · exact ⟨rfl, anti7Cert_31_ok, hidx⟩
  · exact ⟨rfl, anti7Cert_43_ok, hidx⟩
  · exact ⟨rfl, anti7Cert_47_ok, hidx⟩
  · exact ⟨rfl, anti7Cert_55_ok, hidx⟩
  · exact ⟨rfl, anti7Cert_63_ok, hidx⟩
  · exact ⟨rfl, anti7Cert_127_ok, hidx⟩

end BrandtK5
