module
public import BrandtK5.Anti7

/-! Kernel-verified exclusion of red triangles (triangles in O with all three
    edges sharing a common neighbor in a maximum independent set Q, Section 2.2).
    Uses explicit edge / anti-C7 witnesses and exact Nat duals (kernel-decided). -/
@[expose] public section
namespace BrandtK5

section SunSection

def sunAdjB (i j : Nat) : Bool :=
  let a := min i j
  let b := max i j
  (a == 0 && b == 1) || (a == 0 && b == 2) || (a == 1 && b == 2) ||
  (a == 0 && b == 4) || (a == 0 && b == 5) || (a == 1 && b == 3) ||
  (a == 1 && b == 5) || (a == 2 && b == 3) || (a == 2 && b == 4)

def sunPMask (pi : Nat) : Nat :=
  match pi with
  | 0 => 54 | 1 => 45 | 2 => 27 | 3 => 6 | 4 => 5 | 5 => 3
  | 6 => 57 | 7 => 58 | 8 => 60 | _ => 0

def sunTriMasks : List Nat := [7, 14, 21, 35]

def isTFSun (L : Nat) : Bool :=
  !(sunTriMasks.any (fun t => (L &&& t) == t))

inductive SunWit where
  | edge (a b : Nat)
  | c7 (v0 v1 v2 v3 v4 v5 v6 : Nat)
deriving Repr

def sunExtAdj (P L : Nat) (a b : Nat) : Bool :=
  if a == b then false
  else if a < 6 && b < 6 then sunAdjB a b
  else if a == 6 && b < 6 then ((P >>> b) &&& 1) == 1
  else if b == 6 && a < 6 then ((P >>> a) &&& 1) == 1
  else if a == 7 && b < 6 then ((L >>> b) &&& 1) == 1
  else if b == 7 && a < 6 then ((L >>> a) &&& 1) == 1
  else (a == 6 && b == 7) || (a == 7 && b == 6)

def sunWitGet (c : SunWit) (i : Nat) : Nat :=
  match c with
  | .edge _ _ => 0
  | .c7 v0 v1 v2 v3 v4 v5 v6 =>
    match i with
    | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3 | 4 => v4 | 5 => v5 | 6 => v6 | _ => 0

def checkSunWit (pi L : Nat) (wt : SunWit) : Bool :=
  let P := sunPMask pi
  match wt with
  | .edge a b => a < 6 && b < 6 && sunAdjB a b && (((P >>> a) &&& 1) == 1) && (((L >>> a) &&& 1) == 1) &&
                 (((P >>> b) &&& 1) == 1) && (((L >>> b) &&& 1) == 1)
  | .c7 v0 v1 v2 v3 v4 v5 v6 =>
    let vs := [v0, v1, v2, v3, v4, v5, v6]
    vs.all (· < 8) &&
    (List.range 7).all (fun i => (List.range 7).all (fun j =>
      !anti7AdjB i j || sunExtAdj P L (sunWitGet wt i) (sunWitGet wt j)))

def sunBlockWit (pi L : Nat) : Option SunWit :=
  match pi, L with
  | 0, 6 => some (.edge 1 2)
  | 0, 20 => some (.edge 2 4)
  | 0, 22 => some (.edge 1 2)
  | 0, 28 => some (.edge 2 4)
  | 0, 34 => some (.edge 1 5)
  | 0, 38 => some (.edge 1 2)
  | 0, 42 => some (.edge 1 5)
  | 0, 50 => some (.edge 1 5)
  | 0, 52 => some (.edge 2 4)
  | 0, 54 => some (.edge 1 2)
  | 0, 58 => some (.edge 1 5)
  | 0, 60 => some (.edge 2 4)
  | 1, 5 => some (.edge 0 2)
  | 1, 12 => some (.edge 2 3)
  | 1, 13 => some (.edge 0 2)
  | 1, 28 => some (.edge 2 3)
  | 1, 33 => some (.edge 0 5)
  | 1, 37 => some (.edge 0 2)
  | 1, 41 => some (.edge 0 5)
  | 1, 44 => some (.edge 2 3)
  | 1, 45 => some (.edge 0 2)
  | 1, 49 => some (.edge 0 5)
  | 1, 57 => some (.edge 0 5)
  | 1, 60 => some (.edge 2 3)
  | 2, 3 => some (.edge 0 1)
  | 2, 10 => some (.edge 1 3)
  | 2, 11 => some (.edge 0 1)
  | 2, 17 => some (.edge 0 4)
  | 2, 19 => some (.edge 0 1)
  | 2, 25 => some (.edge 0 4)
  | 2, 26 => some (.edge 1 3)
  | 2, 27 => some (.edge 0 1)
  | 2, 42 => some (.edge 1 3)
  | 2, 49 => some (.edge 0 4)
  | 2, 57 => some (.edge 0 4)
  | 2, 58 => some (.edge 1 3)
  | 3, 6 => some (.edge 1 2)
  | 3, 22 => some (.edge 1 2)
  | 3, 38 => some (.edge 1 2)
  | 3, 54 => some (.edge 1 2)
  | 4, 5 => some (.edge 0 2)
  | 4, 13 => some (.edge 0 2)
  | 4, 37 => some (.edge 0 2)
  | 4, 45 => some (.edge 0 2)
  | 5, 3 => some (.edge 0 1)
  | 5, 11 => some (.edge 0 1)
  | 5, 19 => some (.edge 0 1)
  | 5, 27 => some (.edge 0 1)
  | 6, 17 => some (.edge 0 4)
  | 6, 19 => some (.edge 0 4)
  | 6, 25 => some (.edge 0 4)
  | 6, 26 => some (.c7 0 3 4 1 6 2 7)
  | 6, 27 => some (.edge 0 4)
  | 6, 33 => some (.edge 0 5)
  | 6, 37 => some (.edge 0 5)
  | 6, 41 => some (.edge 0 5)
  | 6, 44 => some (.c7 0 3 5 2 6 1 7)
  | 6, 45 => some (.edge 0 5)
  | 6, 49 => some (.edge 0 4)
  | 6, 57 => some (.edge 0 4)
  | 6, 58 => some (.c7 0 3 4 1 6 2 7)
  | 6, 60 => some (.c7 0 3 5 2 6 1 7)
  | 7, 10 => some (.edge 1 3)
  | 7, 11 => some (.edge 1 3)
  | 7, 25 => some (.c7 0 3 4 1 7 2 6)
  | 7, 26 => some (.edge 1 3)
  | 7, 27 => some (.edge 1 3)
  | 7, 34 => some (.edge 1 5)
  | 7, 38 => some (.edge 1 5)
  | 7, 42 => some (.edge 1 3)
  | 7, 50 => some (.edge 1 5)
  | 7, 52 => some (.c7 0 6 2 5 4 1 7)
  | 7, 54 => some (.edge 1 5)
  | 7, 57 => some (.c7 0 3 4 1 7 2 6)
  | 7, 58 => some (.edge 1 3)
  | 7, 60 => some (.c7 0 6 2 5 4 1 7)
  | 8, 12 => some (.edge 2 3)
  | 8, 13 => some (.edge 2 3)
  | 8, 20 => some (.edge 2 4)
  | 8, 22 => some (.edge 2 4)
  | 8, 28 => some (.edge 2 3)
  | 8, 41 => some (.c7 0 3 5 2 7 1 6)
  | 8, 44 => some (.edge 2 3)
  | 8, 45 => some (.edge 2 3)
  | 8, 50 => some (.c7 0 6 1 4 5 2 7)
  | 8, 52 => some (.edge 2 4)
  | 8, 54 => some (.edge 2 4)
  | 8, 57 => some (.c7 0 3 5 2 7 1 6)
  | 8, 58 => some (.c7 0 6 1 4 5 2 7)
  | 8, 60 => some (.edge 2 3)
  | _, _ => none

def sunBlocked (pi L : Nat) : Bool := (sunBlockWit pi L).isSome

theorem sunBlockWit_valid : (List.range 9).all (fun pi => (List.range 64).all (fun L =>
    match sunBlockWit pi L with
    | none => true
    | some wt => checkSunWit pi L wt)) = true := by decide

private theorem sunBlocked_sup : (List.range 9).all (fun pi => (List.range 64).all (fun b =>
    !isTFSun b || ((b &&& sunPMask pi) != sunPMask pi) || sunBlocked pi b)) = true := by decide

private theorem sunPMask_lt64 : ∀ i : Fin 9, sunPMask i.val < 64 := by decide

private theorem sunPMask_bit_sub : ∀ i j : Fin 6, (((sunPMask i.val >>> j.val) &&& 1) == 1) = sunAdjB i.val j.val := by decide

structure SunCert where
  cnt : Nat
  D : Nat
  miss : List (Nat × Nat)
  edge : List (Nat × Nat × Nat)
  meet : List (Nat × Nat × Nat)
  pair : List (Nat × Nat)
  lift : List (Nat × Nat × Nat)

def sunAllowed (cnt L : Nat) : Bool :=
  if cnt == 0 then L != 57 && L != 58 && L != 60
  else if cnt == 1 then L != 58 && L != 60
  else true

def sunSval (c : SunCert) : Nat :=
  assocTotal c.miss + sumList (c.meet.map (·.2.2)) + assocTotal c.pair + sumList (c.lift.map (·.2.2))

def sunMainPos (c : SunCert) (L : Nat) : Nat :=
  sumList (c.miss.map (fun p => if ((L >>> p.1) &&& 1) == 0 then 3 * p.2 else 0)) +
  sumList (c.edge.map (fun t => if (((L >>> t.1) &&& 1) == 1) && (((L >>> t.2.1) &&& 1) == 1) then t.2.2 else 0)) +
  sumList (c.meet.map (fun t => if (((L >>> t.1) &&& 1) == 1) && (((L >>> t.2.1) &&& 1) == 1) then 3 * t.2.2 else 0)) +
  sumList (c.pair.map (fun p => (if sunBlocked p.1 L then 3 * p.2 else 0) + (if (L &&& sunPMask p.1) == sunPMask p.1 then p.2 else 0))) +
  sumList (c.lift.map (fun t => if sunBlocked (6 + t.1) L || (((L >>> t.2.1) &&& 1) == 1) then 3 * t.2.2 else 0))

def sunQPos (c : SunCert) (L : Nat) : Nat :=
  sumList (c.meet.map (fun t => if (((L >>> t.1) &&& 1) == 1) && (((L >>> t.2.1) &&& 1) == 1) then t.2.2 else 3 * t.2.2))

def sunQNeg (c : SunCert) : Nat :=
  sumList (c.edge.map (·.2.2)) + sumList (c.lift.map (fun t => 3 * t.2.2))

def checkSunRow (c : SunCert) (L : Nat) : Bool :=
  !sunAllowed c.cnt L ||
  ((sunMainPos c L >= c.D) &&
   ((L &&& 56 != 0) || (sunMainPos c L + sunQPos c L >= sunQNeg c + c.D)))

def checkSunCert (c : SunCert) : Bool :=
  let s := sunSval c
  (0 < s) && (4 * s <= 3 * c.D) &&
  (List.range 64).all (fun L => !isTFSun L || checkSunRow c L)

def sunCert_0 : SunCert :=
  { cnt := 0, D := 144,
    miss := [(0, 16), (1, 16), (2, 16), (3, 16), (4, 16), (5, 16)],
    edge := [(0, 1, 39), (0, 2, 39), (1, 2, 39)],
    meet := [(0, 1, 3), (0, 2, 3), (1, 2, 3)],
    pair := [],
    lift := [] }
theorem sunCert_0_ok : checkSunCert sunCert_0 = true := by decide

def sunCert_1 : SunCert :=
  { cnt := 1, D := 186,
    miss := [(1, 26), (2, 26), (3, 21), (4, 26), (5, 26)],
    edge := [(1, 2, 69), (1, 5, 6), (2, 4, 6)],
    meet := [],
    pair := [(0, 3)],
    lift := [(0, 4, 5), (0, 5, 5)] }
theorem sunCert_1_ok : checkSunCert sunCert_1 = true := by decide

def sunCert_2 : SunCert :=
  { cnt := 2, D := 78,
    miss := [(0, 7), (1, 7), (2, 6), (3, 7), (4, 7), (5, 6)],
    edge := [(0, 1, 6)],
    meet := [(0, 2, 3), (1, 2, 3)],
    pair := [(6, 3), (7, 3)],
    lift := [(0, 4, 3), (1, 3, 3)] }
theorem sunCert_2_ok : checkSunCert sunCert_2 = true := by decide

private theorem lcongS {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x = g x) : (xs.map f).sum = (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons a r ih =>
    simp only [List.map_cons, List.sum_cons, h a List.mem_cons_self,
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem laddS {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a r ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem lmulS {α : Type} (xs : List α) (c : Nat) (f : α → Nat) :
    (xs.map (fun x => c * f x)).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a r ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

private theorem sumList_eq (xs : List Nat) : sumList xs = xs.sum := by
  induction xs with | nil => rfl | cons a r ih => simp [sumList, ih]

private theorem assocTotal_eq (xs : List (Nat × Nat)) : assocTotal xs = (xs.map (·.2)).sum := by
  induction xs with | nil => rfl | cons a r ih => simp [assocTotal, ih]

private theorem list_sum_leS {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    simp only [List.map_cons, List.sum_cons]
    have := h a List.mem_cons_self
    have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx)); omega

noncomputable def trace6 {n : Nat} (G : Rel n) (f : Fin 6 → Fin n) (v : Fin n) : Nat :=
  (List.range 6).foldl (fun acc i =>
    if h : i < 6 then (if adjB G v (f ⟨i, h⟩) then acc ||| (1 <<< i) else acc) else acc) 0

theorem trace6_lt {n : Nat} (G : Rel n) (f : Fin 6 → Fin n) (v : Fin n) : trace6 G f v < 64 := by
  let bs : Nat → Bool := fun j => if h : j < 6 then adjB G v (f ⟨j, h⟩) else false
  have h1 : trace6 G f v = (List.range 6).foldl (fun acc j => if bs j then acc ||| (1 <<< j) else acc) 0 := by
    unfold trace6
    have aux : ∀ (xs : List Nat) (init : Nat),
        xs.foldl (fun acc j => if h : j < 6 then (if adjB G v (f ⟨j, h⟩) then acc ||| (1 <<< j) else acc) else acc) init =
        xs.foldl (fun acc j => if bs j then acc ||| (1 <<< j) else acc) init := by
      intro xs; induction xs with
      | nil => intro _; rfl
      | cons a r ih =>
        intro init; simp only [List.foldl_cons]
        have he : (if h : a < 6 then (if adjB G v (f ⟨a, h⟩) then init ||| (1 <<< a) else init) else init) =
            (if bs a then init ||| (1 <<< a) else init) := by by_cases ha : a < 6 <;> simp [bs, ha]
        rw [he]; exact ih _
    exact aux (List.range 6) 0
  rw [h1]; exact fold_or_lt_pow bs 6 (List.range 6) 0 (fun i hi => List.mem_range.mp hi) (by decide)

theorem trace6_bit {n : Nat} (G : Rel n) (f : Fin 6 → Fin n) (v : Fin n) (i : Fin 6) :
    (((trace6 G f v >>> i.val) &&& 1) == 1) = adjB G v (f i) := by
  let bs : Nat → Bool := fun j => if h : j < 6 then adjB G v (f ⟨j, h⟩) else false
  have h1 : trace6 G f v = (List.range 6).foldl (fun acc j => if bs j then acc ||| (1 <<< j) else acc) 0 := by
    unfold trace6
    have aux : ∀ (xs : List Nat) (init : Nat),
        xs.foldl (fun acc j => if h : j < 6 then (if adjB G v (f ⟨j, h⟩) then acc ||| (1 <<< j) else acc) else acc) init =
        xs.foldl (fun acc j => if bs j then acc ||| (1 <<< j) else acc) init := by
      intro xs; induction xs with
      | nil => intro _; rfl
      | cons a r ih =>
        intro init; simp only [List.foldl_cons]
        have he : (if h : a < 6 then (if adjB G v (f ⟨a, h⟩) then init ||| (1 <<< a) else init) else init) =
            (if bs a then init ||| (1 <<< a) else init) := by by_cases ha : a < 6 <;> simp [bs, ha]
        rw [he]; exact ih _
    exact aux (List.range 6) 0
  rw [h1, bit_test_fold bs (List.range 6) i.val List.nodup_range]
  have hmem : (List.range 6).contains i.val = true := by simp [List.contains_eq_mem, List.mem_range, i.isLt]
  rw [hmem, Bool.true_and]; simp [bs, i.isLt]

private theorem sun_and_tri_iff (y a b c : Nat) :
    ((y &&& ((1 <<< a) ||| (1 <<< b) ||| (1 <<< c))) == ((1 <<< a) ||| (1 <<< b) ||| (1 <<< c))) = true ↔
    (((y >>> a) &&& 1) == 1) = true ∧ (((y >>> b) &&& 1) == 1) = true ∧ (((y >>> c) &&& 1) == 1) = true := by
  have ht : ∀ z k, (((z >>> k) &&& 1) == 1) = z.testBit k := fun z k => by simp [Nat.testBit, Nat.and_comm]
  have hp : ∀ j k, (1 <<< j).testBit k = decide (k = j) := fun j k => by
    rw [Nat.testBit_shiftLeft]
    by_cases hle : j ≤ k
    · rw [decide_eq_true hle, Bool.true_and]
      cases hk : k - j with
      | zero => simp [show k = j by omega]
      | succ m => simp [show k ≠ j by omega, Nat.testBit_lt_two_pow (Nat.one_lt_pow (Nat.succ_ne_zero m) (by omega))]
    · simp [hle, show k ≠ j by omega]
  rw [beq_iff_eq, ht, ht, ht]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · have := congrArg (fun z => z.testBit a) h; simpa [Nat.testBit_and, Nat.testBit_or, hp] using this
    · have := congrArg (fun z => z.testBit b) h; simpa [Nat.testBit_and, Nat.testBit_or, hp] using this
    · have := congrArg (fun z => z.testBit c) h; simpa [Nat.testBit_and, Nat.testBit_or, hp] using this
  · rintro ⟨ha, hb, hc⟩
    apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_and, Nat.testBit_or, hp]
    by_cases hka : k = a; · subst hka; simp [ha]
    · by_cases hkb : k = b; · subst hkb; simp [hb]
      · by_cases hkc : k = c; · subst hkc; simp [hc]
        · simp [hka, hkb, hkc]

private theorem isTFSun_of_K4Free {n : Nat} (G : Rel n) (w : Fin n → Nat)
    (hK4 : ∀ a b c d, 0 < w a → 0 < w b → 0 < w c → 0 < w d →
      G a b → G a c → G a d → G b c → G b d → G c d → False)
    (f : Fin 6 → Fin n) (hfp : ∀ i, 0 < w (f i))
    (hfe : ∀ i j : Fin 6, sunAdjB i.val j.val = true → G (f i) (f j))
    (v : Fin n) (hwv : 0 < w v) : isTFSun (trace6 G f v) = true := by
  have htri : ∀ a b c : Fin 6, sunAdjB a.val b.val = true → sunAdjB a.val c.val = true →
      sunAdjB b.val c.val = true →
      (((trace6 G f v >>> a.val) &&& 1) == 1) = true →
      (((trace6 G f v >>> b.val) &&& 1) == 1) = true →
      (((trace6 G f v >>> c.val) &&& 1) == 1) = true → False := by
    intro a b c hab hac hbc ha hb hc
    exact hK4 v (f a) (f b) (f c) hwv (hfp a) (hfp b) (hfp c)
      ((adjB_iff G v _).mp ((trace6_bit G f v a).symm.trans ha))
      ((adjB_iff G v _).mp ((trace6_bit G f v b).symm.trans hb))
      ((adjB_iff G v _).mp ((trace6_bit G f v c).symm.trans hc))
      (hfe a b hab) (hfe a c hac) (hfe b c hbc)
  unfold isTFSun
  cases h : sunTriMasks.any (fun t => (trace6 G f v &&& t) == t)
  · rfl
  · exfalso
    obtain ⟨t, ht, hsub⟩ := List.any_eq_true.mp h
    simp only [sunTriMasks, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · have ⟨ha, hb, hc⟩ := (sun_and_tri_iff (trace6 G f v) 0 1 2).mp hsub
      exact htri 0 1 2 (by decide) (by decide) (by decide) ha hb hc
    · have ⟨ha, hb, hc⟩ := (sun_and_tri_iff (trace6 G f v) 1 2 3).mp hsub
      exact htri 1 2 3 (by decide) (by decide) (by decide) ha hb hc
    · have ⟨ha, hb, hc⟩ := (sun_and_tri_iff (trace6 G f v) 0 2 4).mp hsub
      exact htri 0 2 4 (by decide) (by decide) (by decide) ha hb hc
    · have ⟨ha, hb, hc⟩ := (sun_and_tri_iff (trace6 G f v) 0 1 5).mp hsub
      exact htri 0 1 5 (by decide) (by decide) (by decide) ha hb hc

private theorem sun_blocked_no_edge {n : Nat} (G : Rel n) (hs : Simple G) (w : Fin n → Nat)
    (hw : 0 < totalW w)
    (hK4 : ∀ a b c d, 0 < w a → 0 < w b → 0 < w c → 0 < w d →
      G a b → G a c → G a d → G b c → G b d → G c d → False)
    (hstrict : ∀ X Y : BSet n, Eligible G w X Y → 9 * sumW w X + 3 * sumW w Y < 4 * totalW w)
    (f : Fin 6 → Fin n) (hfp : ∀ i, 0 < w (f i))
    (hfe : ∀ i j : Fin 6, sunAdjB i.val j.val = true → G (f i) (f j))
    (pi : Nat) (hpi : pi < 9) (y x : Fin n) (hwy : 0 < w y) (hwx : 0 < w x)
    (hyP : (trace6 G f y &&& sunPMask pi) = sunPMask pi) (hxy : G x y) :
    sunBlocked pi (trace6 G f x) = true → False := by
  intro hblk
  unfold sunBlocked at hblk
  have hv := List.all_eq_true.mp (List.all_eq_true.mp sunBlockWit_valid pi (List.mem_range.mpr hpi))
    (trace6 G f x) (List.mem_range.mpr (trace6_lt G f x))
  cases hbw : sunBlockWit pi (trace6 G f x) with
  | none => rw [hbw] at hblk; cases hblk
  | some wt =>
    rw [hbw] at hv
    have hybit : ∀ j : Fin 6, (((sunPMask pi >>> j.val) &&& 1) == 1) = true → G y (f j) := fun j hPj => by
      have htb : (((trace6 G f y &&& sunPMask pi) >>> j.val) &&& 1 == 1) = (((sunPMask pi >>> j.val) &&& 1) == 1) := by rw [hyP]
      have hand : (((trace6 G f y &&& sunPMask pi) >>> j.val) &&& 1 == 1) =
          ((((trace6 G f y >>> j.val) &&& 1) == 1) && (((sunPMask pi >>> j.val) &&& 1) == 1)) := by
        have ht : ∀ z, (((z >>> j.val) &&& 1) == 1) = z.testBit j.val := fun z => by simp [Nat.testBit, Nat.and_comm]
        rw [ht, ht, ht, Nat.testBit_and]
      rw [hand, hPj, Bool.and_true] at htb
      exact (adjB_iff G y _).mp ((trace6_bit G f y j).symm.trans htb)
    cases wt with
    | edge a b =>
      simp only [checkSunWit, Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨⟨⟨⟨⟨⟨ha6, hb6⟩, hab⟩, hPa⟩, hLa⟩, hPb⟩, hLb⟩ := hv
      exact hK4 x y (f ⟨a, ha6⟩) (f ⟨b, hb6⟩) hwx hwy (hfp _) (hfp _)
        hxy ((adjB_iff G x _).mp ((trace6_bit G f x ⟨a, ha6⟩).symm.trans hLa))
        ((adjB_iff G x _).mp ((trace6_bit G f x ⟨b, hb6⟩).symm.trans hLb))
        (hybit ⟨a, ha6⟩ hPa) (hybit ⟨b, hb6⟩ hPb) (hfe ⟨a, ha6⟩ ⟨b, hb6⟩ hab)
    | c7 v0 v1 v2 v3 v4 v5 v6 =>
      simp only [checkSunWit, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range] at hv
      obtain ⟨hvs, hedges⟩ := hv
      let map8 (k : Nat) : Fin n :=
        if h : k < 6 then f ⟨k, h⟩ else if k == 6 then y else x
      have hmap8_pos : ∀ k, 0 < w (map8 k) := fun k => by
        by_cases hk : k < 6
        · simp [map8, hk, hfp]
        · have h67 : k = 6 ∨ k ≠ 6 := Classical.em _
          rcases h67 with rfl | hne
          · simp [map8, hwy]
          · simp [map8, hk, hne, hwx]
      have hbit_of_mod : ∀ z k, (z >>> k % 2 = 1) → (((z >>> k) &&& 1) == 1) = true := fun z k h => by
        rw [Nat.and_one_is_mod, h]; rfl
      have hmap8_edge : ∀ a b, a < 8 → b < 8 → sunExtAdj (sunPMask pi) (trace6 G f x) a b = true → G (map8 a) (map8 b) := by
        intro a b ha8 hb8 he
        unfold sunExtAdj at he
        by_cases hab : a = b
        · simp [hab] at he
        · have habb : (a == b) = false := beq_false_of_ne hab
          simp only [habb, Bool.false_eq_true, ↓reduceIte] at he
          by_cases ha6 : a < 6 <;> by_cases hb6 : b < 6
          · simp only [ha6, hb6, Bool.and_self, decide_true] at he
            simp [map8, ha6, hb6]; exact hfe ⟨a, ha6⟩ ⟨b, hb6⟩ he
          · have hb67 : b = 6 ∨ b = 7 := by omega
            rcases hb67 with rfl | rfl
            · simp [ha6] at he; simp [map8, ha6]; exact hs.2 _ _ (hybit ⟨a, ha6⟩ (hbit_of_mod _ _ he))
            · simp [ha6] at he; simp [map8, ha6]
              exact hs.2 _ _ ((adjB_iff G x _).mp ((trace6_bit G f x ⟨a, ha6⟩).symm.trans (hbit_of_mod _ _ he)))
          · have ha67 : a = 6 ∨ a = 7 := by omega
            rcases ha67 with rfl | rfl
            · simp [hb6] at he; simp [map8, hb6]; exact hybit ⟨b, hb6⟩ (hbit_of_mod _ _ he)
            · simp [hb6] at he; simp [map8, hb6]
              exact (adjB_iff G x _).mp ((trace6_bit G f x ⟨b, hb6⟩).symm.trans (hbit_of_mod _ _ he))
          · have ha67 : a = 6 ∨ a = 7 := by omega
            have hb67 : b = 6 ∨ b = 7 := by omega
            rcases ha67 with rfl | rfl <;> rcases hb67 with rfl | rfl
            · exact False.elim (hab rfl)
            · simp [map8]; exact hs.2 _ _ hxy
            · simp [map8]; exact hxy
            · exact False.elim (hab rfl)
      let g : Fin 7 → Fin n := fun i => map8 (sunWitGet (.c7 v0 v1 v2 v3 v4 v5 v6) i.val)
      have hget_lt : ∀ i : Fin 7, sunWitGet (.c7 v0 v1 v2 v3 v4 v5 v6) i.val < 8 := fun i => by
        have h7 : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 := by omega
        rcases h7 with h | h | h | h | h | h | h <;> simp only [sunWitGet, h]
        · exact hvs v0 (by simp)
        · exact hvs v1 (by simp)
        · exact hvs v2 (by simp)
        · exact hvs v3 (by simp)
        · exact hvs v4 (by simp)
        · exact hvs v5 (by simp)
        · exact hvs v6 (by simp)
      exact anti7_excluded G hs w hw hK4 hstrict g (fun i => hmap8_pos _) (fun i j hij => by
        have hrel := hedges i.val i.isLt j.val j.isLt
        simp only [hij, Bool.not_true, Bool.false_or] at hrel
        exact hmap8_edge _ _ (hget_lt i) (hget_lt j) hrel)

private theorem sun_cert_sound {n : Nat} (G : Rel n) (hs : Simple G) (w : Fin n → Nat)
    (hw : 0 < totalW w)
    (hK4 : ∀ a b c d, 0 < w a → 0 < w b → 0 < w c → 0 < w d →
      G a b → G a c → G a d → G b c → G b d → G c d → False)
    (hstrict : ∀ X Y : BSet n, Eligible G w X Y → 9 * sumW w X + 3 * sumW w Y < 4 * totalW w)
    (Q : BSet n) (hQpos : ∀ v, Q v = true → 0 < w v) (hQind : IsIndep G Q)
    (hQmax : ∀ I : BSet n, (∀ v, I v = true → 0 < w v) → IsIndep G I → sumW w I ≤ sumW w Q)
    (f : Fin 6 → Fin n) (hfp : ∀ i, 0 < w (f i))
    (hfe : ∀ i j : Fin 6, sunAdjB i.val j.val = true → G (f i) (f j))
    (hfQ : ∀ i : Fin 6, Q (f i) = true ↔ 3 ≤ i.val)
    (c : SunCert) (hc : checkSunCert c = true)
    (hidx_ok : c.miss.all (·.1 < 6) = true ∧
               c.edge.all (fun t => t.1 < 6 && t.2.1 < 6 && sunAdjB t.1 t.2.1) = true ∧
               c.meet.all (fun t => t.1 < 6 && t.2.1 < 6 && sunAdjB t.1 t.2.1 && (t.1 < 3) && (t.2.1 < 3)) = true ∧
               c.pair.all (fun p => p.1 < 6 + c.cnt) = true ∧
               c.lift.all (fun t => t.1 < c.cnt && t.2.1 < 6 && (((sunPMask (6 + t.1) >>> t.2.1) &&& 1) == 1)) = true ∧
               c.cnt ≤ 2) :
    (∀ v, 0 < w v → sunAllowed c.cnt (trace6 G f v) = true) →
    (∀ i : Nat, i < c.cnt → ∃ z : Fin n, 0 < w z ∧ trace6 G f z = sunPMask (6 + i)) → False := by
  intro hallw hwitB
  simp only [checkSunCert, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hc
  obtain ⟨⟨hs_pos, hs_le⟩, hrows⟩ := hc
  let _ := hrows
  obtain ⟨hmiss_i, hedge_i, hmeet_i, hpair_i, hlift_i, hcnt_le⟩ := hidx_ok
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hmiss_i hedge_i hmeet_i hpair_i hlift_i
  let L := trace6 G f
  let W := totalW w
  let rowSum (g : Fin n → Nat) : Nat := ((List.finRange n).map (fun v => w v * g v)).sum
  have htrace_sub_A : ∀ i : Fin 6, (L (f i) &&& sunPMask i.val) = sunPMask i.val := fun i => by
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and]
    by_cases hk : k < 6
    · have hpb := sunPMask_bit_sub i ⟨k, hk⟩
      have htb : ∀ z, (((z >>> k) &&& 1) == 1) = z.testBit k := fun z => by simp [Nat.testBit, Nat.and_comm]
      rw [← htb (L (f i)), ← htb (sunPMask i.val), trace6_bit G f (f i) ⟨k, hk⟩, hpb]
      cases ha : sunAdjB i.val k
      · simp
      · simp [(adjB_iff G _ _).mpr (hfe i ⟨k, hk⟩ ha)]
    · have hlt : sunPMask i.val < 2 ^ k :=
        Nat.lt_of_lt_of_le (sunPMask_lt64 ⟨i.val, by omega⟩) (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt hk))
      simp [Nat.testBit_lt_two_pow hlt]
  have htrace_self_B : ∀ i : Nat, i < c.cnt → ∃ z, 0 < w z ∧ (L z &&& sunPMask (6 + i)) = sunPMask (6 + i) := by
    intro i hi; obtain ⟨z, hwz, hzL⟩ := hwitB i hi; exact ⟨z, hwz, by dsimp only [L]; rw [hzL, Nat.and_self]⟩
  have hQ_bit_zero : ∀ v : Fin n, Q v = true → (L v &&& 56) = 0 := by
    intro v hvQ
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hk : k = 3 ∨ k = 4 ∨ k = 5
    · have hk6 : k < 6 := by omega
      have hno : ¬ G v (f ⟨k, hk6⟩) := hQind v (f ⟨k, hk6⟩) hvQ ((hfQ ⟨k, hk6⟩).mpr (by dsimp only; omega))
      have ht : (((L v >>> k) &&& 1) == 1) = (L v).testBit k := by simp [Nat.testBit, Nat.and_comm]
      rw [← ht, trace6_bit G f v ⟨k, hk6⟩, (adjB_false_iff G _ _).mpr hno]; simp
    · have h56 : (56 : Nat).testBit k = false := by
        by_cases h6 : k < 6
        · have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
          rcases this with rfl | rfl | rfl <;> decide
        · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 56 < 64) (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt h6)))
      simp [h56]
  -- Generic bound summation
  have sum_strict : ∀ {α : Type} (xs : List α) (lhs : α → Nat) (wt : α → Nat),
      (∀ a ∈ xs, 3 * lhs a ≤ 4 * wt a * W ∧ (0 < wt a → 3 * lhs a < 4 * wt a * W)) →
      3 * (xs.map lhs).sum ≤ 4 * (xs.map wt).sum * W ∧
      (0 < (xs.map wt).sum → 3 * (xs.map lhs).sum < 4 * (xs.map wt).sum * W) := by
    intro α xs lhs wt hper; induction xs with
    | nil => simp
    | cons a r ih =>
      simp only [List.map_cons, List.sum_cons, Nat.mul_add, Nat.add_mul]
      have ha := hper a List.mem_cons_self
      have hr := ih (fun x hx => hper x (List.mem_cons_of_mem _ hx))
      refine ⟨by omega, fun hpos => ?_⟩
      by_cases ha0 : 0 < wt a
      · have := ha.2 ha0; omega
      · have := hr.2 (by omega); omega
  -- 1. miss rows
  have hmiss := sum_strict c.miss (fun p => rowSum (fun v => if ((L v >>> p.1) &&& 1) == 0 then 3 * p.2 else 0)) (·.2) (fun p hp => by
    have hp6 : p.1 < 6 := hmiss_i p hp
    let X : BSet n := fun v => decide (0 < w v) && (((L v >>> p.1) &&& 1) == 0)
    let Y : BSet n := singletonB (f ⟨p.1, hp6⟩)
    have hst := hstrict X Y ⟨fun v hv => by simp [X] at hv; exact hv.1,
      fun v hv => by simp [Y, singletonB] at hv; rw [hv]; exact hfp _,
      ⟨f ⟨p.1, hp6⟩, by
        simp only [X, Bool.and_eq_true, decide_eq_true_eq, mask_bit_zero_iff, Bool.not_eq_true']
        refine ⟨hfp _, ?_⟩
        change ((trace6 G f (f ⟨p.1, hp6⟩) >>> p.1) &&& 1 == 1) = false
        rw [trace6_bit G f (f ⟨p.1, hp6⟩) ⟨p.1, hp6⟩]
        exact (adjB_false_iff G _ _).mpr (hs.1 _)⟩,
      ⟨f ⟨p.1, hp6⟩, by simp [Y, singletonB]⟩,
      fun x y hx hy hxy => by
        simp [Y, singletonB] at hy; rw [hy] at hxy
        simp only [X, Bool.and_eq_true, mask_bit_zero_iff, Bool.not_eq_true'] at hx
        have hxf : ((trace6 G f x >>> p.1) &&& 1 == 1) = false := hx.2
        rw [trace6_bit G f x ⟨p.1, hp6⟩] at hxf
        exact ((adjB_false_iff G _ _).mp hxf) hxy⟩
    have hYp : 0 < sumW w Y := sumW_pos_of_mem w (A := Y) (v := f ⟨p.1, hp6⟩) (by simp [Y, singletonB]) (hfp _)
    have h9X : 9 * sumW w X < 4 * W := by omega
    have heq : rowSum (fun v => if ((L v >>> p.1) &&& 1) == 0 then 3 * p.2 else 0) = 3 * p.2 * sumW w X := by
      unfold rowSum sumW; rw [← lmulS]; refine lcongS _ _ _ (fun v _ => by
        by_cases hwv : 0 < w v
        · dsimp only
          have hbit0 : (L v >>> p.1 &&& 1 == 0) = decide (L v >>> p.1 % 2 = 0) := by
            rw [Nat.and_one_is_mod]; cases L v >>> p.1 % 2 with | zero => rfl | succ m => simp
          cases h0 : (((L v >>> p.1) &&& 1) == 0)
          · have hf : ¬ (L v >>> p.1 % 2 = 0) := by rw [hbit0] at h0; simpa using h0
            simp [X, hwv, hf]
          · have ht : L v >>> p.1 % 2 = 0 := by rw [hbit0] at h0; simpa using h0
            simp [X, hwv, ht]; rw [Nat.mul_comm (w v)]
        · simp [show w v = 0 by omega])
    rw [heq]
    have hL' : 3 * (3 * p.2 * sumW w X) = p.2 * (9 * sumW w X) := by
      calc 3 * (3 * p.2 * sumW w X) = 3 * (3 * (p.2 * sumW w X)) := by rw [Nat.mul_assoc]
        _ = 9 * (p.2 * sumW w X) := by rw [← Nat.mul_assoc]
        _ = p.2 * (9 * sumW w X) := by rw [Nat.mul_left_comm]
    have hR' : 4 * p.2 * W = p.2 * (4 * W) := by rw [Nat.mul_assoc, Nat.mul_left_comm 4 p.2 W]
    rw [hL', hR']; exact ⟨Nat.mul_le_mul_left p.2 (Nat.le_of_lt h9X), fun hm => Nat.mul_lt_mul_of_pos_left h9X hm⟩)
  -- 2. edge rows: |P_{ab}| <= |Q|
  have hedge : (c.edge.map (fun t => rowSum (fun v => if (((L v >>> t.1) &&& 1) == 1) && (((L v >>> t.2.1) &&& 1) == 1) then t.2.2 else 0))).sum ≤
      (c.edge.map (·.2.2)).sum * sumW w Q := by
    have hper : ∀ t ∈ c.edge, rowSum (fun v => if (((L v >>> t.1) &&& 1) == 1) && (((L v >>> t.2.1) &&& 1) == 1) then t.2.2 else 0) ≤ t.2.2 * sumW w Q := by
      intro t ht; obtain ⟨⟨ha6, hb6⟩, hab⟩ := hedge_i t ht
      let P : BSet n := fun v => decide (0 < w v) && ((((L v >>> t.1) &&& 1) == 1) && (((L v >>> t.2.1) &&& 1) == 1))
      have hPind : IsIndep G P := fun x y hx hy hxy => by
        simp only [P, Bool.and_eq_true, decide_eq_true_eq] at hx hy
        exact hK4 x y (f ⟨t.1, ha6⟩) (f ⟨t.2.1, hb6⟩) hx.1 hy.1 (hfp _) (hfp _)
          hxy ((adjB_iff G _ _).mp ((trace6_bit G f x ⟨t.1, ha6⟩).symm.trans hx.2.1))
          ((adjB_iff G _ _).mp ((trace6_bit G f x ⟨t.2.1, hb6⟩).symm.trans hx.2.2))
          ((adjB_iff G _ _).mp ((trace6_bit G f y ⟨t.1, ha6⟩).symm.trans hy.2.1))
          ((adjB_iff G _ _).mp ((trace6_bit G f y ⟨t.2.1, hb6⟩).symm.trans hy.2.2))
          (hfe ⟨t.1, ha6⟩ ⟨t.2.1, hb6⟩ hab)
      have hPle : sumW w P ≤ sumW w Q := hQmax P (fun v hv => by simp [P] at hv; exact hv.1) hPind
      have heq : rowSum (fun v => if (((L v >>> t.1) &&& 1) == 1) && (((L v >>> t.2.1) &&& 1) == 1) then t.2.2 else 0) = t.2.2 * sumW w P := by
        unfold rowSum sumW; rw [← lmulS]; refine lcongS _ _ _ (fun v _ => by
          by_cases hwv : 0 < w v
          · dsimp only
            cases h0 : ((((L v >>> t.1) &&& 1) == 1) && (((L v >>> t.2.1) &&& 1) == 1))
            · simp only [P, hwv, decide_true, Bool.true_and, h0, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero]
            · simp only [P, hwv, decide_true, Bool.true_and, h0, ↓reduceIte]; rw [Nat.mul_comm (w v)]
          · simp [show w v = 0 by omega])
      rw [heq]; exact Nat.mul_le_mul_left t.2.2 hPle
    have hsum_le_e : ∀ xs : List (Nat × Nat × Nat),
        (∀ t ∈ xs, rowSum (fun v => if (((L v >>> t.1) &&& 1) == 1) && (((L v >>> t.2.1) &&& 1) == 1) then t.2.2 else 0) ≤ t.2.2 * sumW w Q) →
        (xs.map (fun t => rowSum (fun v => if (((L v >>> t.1) &&& 1) == 1) && (((L v >>> t.2.1) &&& 1) == 1) then t.2.2 else 0))).sum ≤
        (xs.map (·.2.2)).sum * sumW w Q := by
      intro xs hp; induction xs with
      | nil => simp
      | cons a r ih =>
        simp only [List.map_cons, List.sum_cons, Nat.add_mul]
        have := hp a List.mem_cons_self
        have := ih (fun x hx => hp x (List.mem_cons_of_mem _ hx)); omega
    exact hsum_le_e c.edge hper
  -- 3. meet rows: 9*|Q ∪ P_{ab}| + 3*|Q ∩ P_{ab}| < 4*W
  have hmeet := sum_strict c.meet
    (fun t => rowSum (fun v =>
      (if Q v then (if (((L v >>> t.1) &&& 1) == 1) && (((L v >>> t.2.1) &&& 1) == 1) then t.2.2 else 0) + 3 * t.2.2 else
       (if (((L v >>> t.1) &&& 1) == 1) && (((L v >>> t.2.1) &&& 1) == 1) then 3 * t.2.2 else 0))))
    (·.2.2) (fun t ht => by
      obtain ⟨⟨⟨⟨ha6, hb6⟩, hab⟩, ha3⟩, hb3⟩ := hmeet_i t ht
      let P : BSet n := fun v => decide (0 < w v) && ((((L v >>> t.1) &&& 1) == 1) && (((L v >>> t.2.1) &&& 1) == 1))
      let X : BSet n := setUnion Q P
      let Y : BSet n := setInter Q P
      have hPind : IsIndep G P := fun x y hx hy hxy => by
        simp only [P, Bool.and_eq_true, decide_eq_true_eq] at hx hy
        exact hK4 x y (f ⟨t.1, ha6⟩) (f ⟨t.2.1, hb6⟩) hx.1 hy.1 (hfp _) (hfp _)
          hxy ((adjB_iff G _ _).mp ((trace6_bit G f x ⟨t.1, ha6⟩).symm.trans hx.2.1))
          ((adjB_iff G _ _).mp ((trace6_bit G f x ⟨t.2.1, hb6⟩).symm.trans hx.2.2))
          ((adjB_iff G _ _).mp ((trace6_bit G f y ⟨t.1, ha6⟩).symm.trans hy.2.1))
          ((adjB_iff G _ _).mp ((trace6_bit G f y ⟨t.2.1, hb6⟩).symm.trans hy.2.2))
          (hfe ⟨t.1, ha6⟩ ⟨t.2.1, hb6⟩ hab)
      have hwit_Y : ∃ u, Y u = true := by
        have h3 : (t.1 = 0 ∧ t.2.1 = 1) ∨ (t.1 = 1 ∧ t.2.1 = 0) ∨
                  (t.1 = 0 ∧ t.2.1 = 2) ∨ (t.1 = 2 ∧ t.2.1 = 0) ∨
                  (t.1 = 1 ∧ t.2.1 = 2) ∨ (t.1 = 2 ∧ t.2.1 = 1) := by
          have : t.1 ≠ t.2.1 := fun e => by
            rw [e] at hab
            have hmin : min t.2.1 t.2.1 = t.2.1 := Nat.min_self _
            have hmax : max t.2.1 t.2.1 = t.2.1 := Nat.max_self _
            unfold sunAdjB at hab; dsimp only at hab; rw [hmin, hmax] at hab
            have h3' : t.2.1 = 0 ∨ t.2.1 = 1 ∨ t.2.1 = 2 := by omega
            rcases h3' with h | h | h <;> simp [h] at hab
          omega
        have hmk : ∀ (q : Fin 6) (a b : Fin 6), 3 ≤ q.val → sunAdjB q.val a.val = true → sunAdjB q.val b.val = true →
            t.1 = a.val → t.2.1 = b.val → Y (f q) = true := fun q a b hq3 hqa hqb e1 e2 => by
          simp only [Y, P, setInter, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨(hfQ q).mpr hq3, hfp q, ?_, ?_⟩
          · rw [e1]; change ((trace6 G f (f q) >>> a.val) &&& 1 == 1) = true
            rw [trace6_bit G f (f q) a]; exact (adjB_iff G _ _).mpr (hfe q a hqa)
          · rw [e2]; change ((trace6 G f (f q) >>> b.val) &&& 1 == 1) = true
            rw [trace6_bit G f (f q) b]; exact (adjB_iff G _ _).mpr (hfe q b hqb)
        rcases h3 with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact ⟨f 5, hmk 5 0 1 (by decide) (by decide) (by decide) e1 e2⟩
        · exact ⟨f 5, hmk 5 1 0 (by decide) (by decide) (by decide) e1 e2⟩
        · exact ⟨f 4, hmk 4 0 2 (by decide) (by decide) (by decide) e1 e2⟩
        · exact ⟨f 4, hmk 4 2 0 (by decide) (by decide) (by decide) e1 e2⟩
        · exact ⟨f 3, hmk 3 1 2 (by decide) (by decide) (by decide) e1 e2⟩
        · exact ⟨f 3, hmk 3 2 1 (by decide) (by decide) (by decide) e1 e2⟩
      obtain ⟨y0, hy0⟩ := hwit_Y
      have hst := hstrict X Y ⟨
        fun v hv => by simp [X, setUnion, P] at hv; rcases hv with h | h; exact hQpos v h; exact h.1,
        fun v hv => by simp [Y, setInter] at hv; exact hQpos v hv.1,
        ⟨y0, by simp [X, setUnion]; left; simp [Y, setInter] at hy0; exact hy0.1⟩,
        ⟨y0, hy0⟩,
        fun x y hx hy => by
          simp [X, setUnion] at hx; simp [Y, setInter] at hy
          rcases hx with hx | hx
          · exact hQind x y hx hy.1
          · exact hPind x y hx hy.2⟩
      have heq : rowSum (fun v =>
          (if Q v then (if (((L v >>> t.1) &&& 1) == 1) && (((L v >>> t.2.1) &&& 1) == 1) then t.2.2 else 0) + 3 * t.2.2 else
           (if (((L v >>> t.1) &&& 1) == 1) && (((L v >>> t.2.1) &&& 1) == 1) then 3 * t.2.2 else 0))) =
          t.2.2 * (3 * sumW w X + sumW w Y) := by
        unfold rowSum sumW; rw [← lmulS _ 3, ← laddS, ← lmulS]
        refine lcongS _ _ _ (fun v _ => ?_)
        by_cases hwv : 0 < w v
        · cases hq : Q v <;> cases hp : ((((L v >>> t.1) &&& 1) == 1) && (((L v >>> t.2.1) &&& 1) == 1)) <;>
          simp only [X, Y, P, setUnion, setInter, hwv, decide_true, Bool.true_and, hq, hp,
            Bool.false_eq_true, Bool.true_or, Bool.false_or, Bool.true_and, Bool.false_and,
            ↓reduceIte, Nat.add_zero, Nat.zero_add, Nat.mul_zero]
          all_goals first | rfl | (simp only [Nat.mul_add]; ac_rfl) | ac_rfl
        · simp [show w v = 0 by omega]
      rw [heq]
      have hL' : 3 * (t.2.2 * (3 * sumW w X + sumW w Y)) = t.2.2 * (9 * sumW w X + 3 * sumW w Y) := by
        rw [Nat.mul_left_comm, Nat.mul_add]; congr 1; omega
      have hR' : 4 * t.2.2 * W = t.2.2 * (4 * W) := by rw [Nat.mul_assoc, Nat.mul_left_comm 4 t.2.2 W]
      rw [hL', hR']; exact ⟨Nat.mul_le_mul_left t.2.2 (Nat.le_of_lt hst), fun hm => Nat.mul_lt_mul_of_pos_left hst hm⟩)
  -- 4. pair rows
  have hpair := sum_strict c.pair
    (fun p => rowSum (fun v => (if sunBlocked p.1 (L v) then 3 * p.2 else 0) + (if (L v &&& sunPMask p.1) == sunPMask p.1 then p.2 else 0)))
    (·.2) (fun p hp => by
      have hp_lt := hpair_i p hp
      have hp9 : p.1 < 9 := by omega
      have hwit_y : ∃ y0, 0 < w y0 ∧ (L y0 &&& sunPMask p.1) = sunPMask p.1 := by
        by_cases h6 : p.1 < 6
        · exact ⟨f ⟨p.1, h6⟩, hfp _, htrace_sub_A ⟨p.1, h6⟩⟩
        · have hsub : p.1 - 6 < c.cnt := by omega
          have he : 6 + (p.1 - 6) = p.1 := by omega
          obtain ⟨z, hwz, hz⟩ := htrace_self_B (p.1 - 6) hsub
          exact ⟨z, hwz, he ▸ hz⟩
      obtain ⟨y0, hwy0, hy0P⟩ := hwit_y
      let X : BSet n := fun v => decide (0 < w v) && sunBlocked p.1 (L v)
      let Y : BSet n := fun v => decide (0 < w v) && ((L v &&& sunPMask p.1) == sunPMask p.1)
      have hblk_y : sunBlocked p.1 (L y0) = true := by
        have htf_y := isTFSun_of_K4Free G w hK4 f hfp hfe y0 hwy0
        have hs' := List.all_eq_true.mp (List.all_eq_true.mp sunBlocked_sup p.1 (List.mem_range.mpr hp9))
          (L y0) (List.mem_range.mpr (trace6_lt G f y0))
        have htf_b : isTFSun (L y0) = true := htf_y
        simpa [htf_b, hy0P] using hs'
      have hst := hstrict X Y ⟨
        fun v hv => by simp [X] at hv; exact hv.1,
        fun v hv => by simp [Y] at hv; exact hv.1,
        ⟨y0, by simp [X, hwy0, hblk_y]⟩,
        ⟨y0, by simp [Y, hwy0, hy0P]⟩,
        fun x y hx hy hxy => by
          simp [X] at hx; simp [Y] at hy
          exact sun_blocked_no_edge G hs w hw hK4 hstrict f hfp hfe p.1 hp9 y x hy.1 hx.1 hy.2 hxy hx.2⟩
      have heq : rowSum (fun v => (if sunBlocked p.1 (L v) then 3 * p.2 else 0) + (if (L v &&& sunPMask p.1) == sunPMask p.1 then p.2 else 0)) =
          p.2 * (3 * sumW w X + sumW w Y) := by
        unfold rowSum sumW; rw [← lmulS _ 3, ← laddS, ← lmulS]
        refine lcongS _ _ _ (fun v _ => by
          by_cases hwv : 0 < w v
          · cases hb : sunBlocked p.1 (L v) <;> cases he : ((L v &&& sunPMask p.1) == sunPMask p.1) <;>
            simp only [X, Y, hwv, decide_true, Bool.true_and, hb, he,
              Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.zero_add, Nat.mul_zero]
            all_goals first | rfl | (simp only [Nat.mul_add]; ac_rfl) | ac_rfl
          · simp [show w v = 0 by omega])
      rw [heq]
      have hL' : 3 * (p.2 * (3 * sumW w X + sumW w Y)) = p.2 * (9 * sumW w X + 3 * sumW w Y) := by
        rw [Nat.mul_left_comm, Nat.mul_add]; congr 1; omega
      have hR' : 4 * p.2 * W = p.2 * (4 * W) := by rw [Nat.mul_assoc, Nat.mul_left_comm 4 p.2 W]
      rw [hL', hR']; exact ⟨Nat.mul_le_mul_left p.2 (Nat.le_of_lt hst), fun hm => Nat.mul_lt_mul_of_pos_left hst hm⟩)
  -- 5. lift rows: 9 * |X_P ∪ N(j)| < 4 * W + 9 * |Q|
  have hlift : 3 * (c.lift.map (fun t => rowSum (fun v =>
      if sunBlocked (6 + t.1) (L v) || (((L v >>> t.2.1) &&& 1) == 1) then 3 * t.2.2 else 0))).sum ≤
      4 * (c.lift.map (·.2.2)).sum * W + 3 * (c.lift.map (fun t => 3 * t.2.2 * sumW w Q)).sum ∧
      (0 < (c.lift.map (·.2.2)).sum →
        3 * (c.lift.map (fun t => rowSum (fun v =>
          if sunBlocked (6 + t.1) (L v) || (((L v >>> t.2.1) &&& 1) == 1) then 3 * t.2.2 else 0))).sum <
        4 * (c.lift.map (·.2.2)).sum * W + 3 * (c.lift.map (fun t => 3 * t.2.2 * sumW w Q)).sum) := by
    have hper : ∀ t ∈ c.lift,
        3 * rowSum (fun v => if sunBlocked (6 + t.1) (L v) || (((L v >>> t.2.1) &&& 1) == 1) then 3 * t.2.2 else 0) ≤
        4 * t.2.2 * W + 3 * (3 * t.2.2 * sumW w Q) ∧
        (0 < t.2.2 → 3 * rowSum (fun v => if sunBlocked (6 + t.1) (L v) || (((L v >>> t.2.1) &&& 1) == 1) then 3 * t.2.2 else 0) <
          4 * t.2.2 * W + 3 * (3 * t.2.2 * sumW w Q)) := by
      intro t ht; obtain ⟨⟨ht_cnt, hj6⟩, hjP⟩ := hlift_i t ht
      obtain ⟨z, hwz, hzL⟩ := hwitB t.1 ht_cnt
      have hzj : G z (f ⟨t.2.1, hj6⟩) :=
        (adjB_iff G _ _).mp ((trace6_bit G f z ⟨t.2.1, hj6⟩).symm.trans (by rw [hzL]; exact hjP))
      let U : BSet n := fun v => decide (0 < w v) && (sunBlocked (6 + t.1) (L v) || (((L v >>> t.2.1) &&& 1) == 1))
      let X : BSet n := setDiff U (nbrB G z)
      let I : BSet n := setInter U (nbrB G z)
      have hpart := sumW_diff_add_inter w U (nbrB G z)
      have hIind : IsIndep G I := fun x y hx hy hxy => by
        simp only [I, setInter, U, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, nbrB, adjB_iff] at hx hy
        have hx_nb : ¬ sunBlocked (6 + t.1) (L x) = true := fun hb =>
          sun_blocked_no_edge G hs w hw hK4 hstrict f hfp hfe (6 + t.1) (by omega) z x hwz hx.1.1 (by change trace6 G f z &&& sunPMask (6 + t.1) = sunPMask (6 + t.1); rw [hzL, Nat.and_self]) (hs.2 _ _ hx.2) hb
        have hy_nb : ¬ sunBlocked (6 + t.1) (L y) = true := fun hb =>
          sun_blocked_no_edge G hs w hw hK4 hstrict f hfp hfe (6 + t.1) (by omega) z y hwz hy.1.1 (by change trace6 G f z &&& sunPMask (6 + t.1) = sunPMask (6 + t.1); rw [hzL, Nat.and_self]) (hs.2 _ _ hy.2) hb
        have hxj : G x (f ⟨t.2.1, hj6⟩) := (adjB_iff G _ _).mp ((trace6_bit G f x ⟨t.2.1, hj6⟩).symm.trans (hx.1.2.resolve_left hx_nb))
        have hyj : G y (f ⟨t.2.1, hj6⟩) := (adjB_iff G _ _).mp ((trace6_bit G f y ⟨t.2.1, hj6⟩).symm.trans (hy.1.2.resolve_left hy_nb))
        exact hK4 x y z (f ⟨t.2.1, hj6⟩) hx.1.1 hy.1.1 hwz (hfp _) hxy (hs.2 _ _ hx.2) hxj (hs.2 _ _ hy.2) hyj hzj
      have hIle : sumW w I ≤ sumW w Q := hQmax I (fun v hv => by simp [I, setInter, U] at hv; exact hv.1.1) hIind
      have h9X : 9 * sumW w X < 4 * W := by
        by_cases hXe : NonemptyB X
        · have hst := hstrict X (singletonB z) ⟨
            fun v hv => by simp [X, setDiff, U] at hv; exact hv.1.1,
            fun v hv => by simp [singletonB] at hv; rw [hv]; exact hwz,
            hXe, ⟨z, by simp [singletonB]⟩,
            fun x y hx hy hxy => by
              simp [singletonB] at hy; rw [hy] at hxy
              simp [X, setDiff, nbrB, (adjB_iff G _ _).mpr (hs.2 _ _ hxy)] at hx⟩
          have hzp : 0 < sumW w (singletonB z) := sumW_pos_of_mem w (A := singletonB z) (v := z) (by simp [singletonB]) hwz
          omega
        · have h0 : sumW w X = 0 := (sumW_eq_zero_iff w X).mpr (fun v hv => False.elim (hXe ⟨v, hv⟩))
          rw [h0]; omega
      have h9U : 9 * sumW w U < 4 * W + 9 * sumW w Q := by change sumW w X + sumW w I = sumW w U at hpart; omega
      have heq : rowSum (fun v => if sunBlocked (6 + t.1) (L v) || (((L v >>> t.2.1) &&& 1) == 1) then 3 * t.2.2 else 0) =
          3 * t.2.2 * sumW w U := by
        unfold rowSum sumW; rw [← lmulS]; refine lcongS _ _ _ (fun v _ => by
          by_cases hwv : 0 < w v
          · dsimp only
            cases hb : (sunBlocked (6 + t.1) (L v) || (((L v >>> t.2.1) &&& 1) == 1))
            · simp only [U, hwv, decide_true, Bool.true_and, hb, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero]
            · simp only [U, hwv, decide_true, Bool.true_and, hb, ↓reduceIte]; rw [Nat.mul_comm (w v)]
          · simp [show w v = 0 by omega])
      rw [heq]
      have hL' : 3 * (3 * t.2.2 * sumW w U) = t.2.2 * (9 * sumW w U) := by
        calc 3 * (3 * t.2.2 * sumW w U) = 3 * (3 * (t.2.2 * sumW w U)) := by rw [Nat.mul_assoc]
          _ = 9 * (t.2.2 * sumW w U) := by rw [← Nat.mul_assoc]
          _ = t.2.2 * (9 * sumW w U) := by rw [Nat.mul_left_comm]
      have hR' : 4 * t.2.2 * W + 3 * (3 * t.2.2 * sumW w Q) = t.2.2 * (4 * W + 9 * sumW w Q) := by
        rw [Nat.mul_add]
        congr 1
        · rw [Nat.mul_assoc, Nat.mul_left_comm 4 t.2.2 W]
        · calc 3 * (3 * t.2.2 * sumW w Q) = 3 * (3 * (t.2.2 * sumW w Q)) := by rw [Nat.mul_assoc]
            _ = 9 * (t.2.2 * sumW w Q) := by rw [← Nat.mul_assoc]
            _ = t.2.2 * (9 * sumW w Q) := by rw [Nat.mul_left_comm]
      rw [hL', hR']; exact ⟨Nat.mul_le_mul_left t.2.2 (Nat.le_of_lt h9U), fun hm => Nat.mul_lt_mul_of_pos_left h9U hm⟩
    have hsum_l : ∀ xs : List (Nat × Nat × Nat),
        (∀ t ∈ xs, 3 * rowSum (fun v => if sunBlocked (6 + t.1) (L v) || (((L v >>> t.2.1) &&& 1) == 1) then 3 * t.2.2 else 0) ≤
            4 * t.2.2 * W + 3 * (3 * t.2.2 * sumW w Q) ∧
          (0 < t.2.2 → 3 * rowSum (fun v => if sunBlocked (6 + t.1) (L v) || (((L v >>> t.2.1) &&& 1) == 1) then 3 * t.2.2 else 0) <
            4 * t.2.2 * W + 3 * (3 * t.2.2 * sumW w Q))) →
        3 * (xs.map (fun t => rowSum (fun v => if sunBlocked (6 + t.1) (L v) || (((L v >>> t.2.1) &&& 1) == 1) then 3 * t.2.2 else 0))).sum ≤
        4 * (xs.map (·.2.2)).sum * W + 3 * (xs.map (fun t => 3 * t.2.2 * sumW w Q)).sum ∧
        (0 < (xs.map (·.2.2)).sum →
          3 * (xs.map (fun t => rowSum (fun v => if sunBlocked (6 + t.1) (L v) || (((L v >>> t.2.1) &&& 1) == 1) then 3 * t.2.2 else 0))).sum <
          4 * (xs.map (·.2.2)).sum * W + 3 * (xs.map (fun t => 3 * t.2.2 * sumW w Q)).sum) := by
      intro xs hp; induction xs with
      | nil => simp
      | cons a r ih =>
        simp only [List.map_cons, List.sum_cons, Nat.mul_add, Nat.add_mul]
        have ha := hp a List.mem_cons_self
        have hr := ih (fun x hx => hp x (List.mem_cons_of_mem _ hx))
        refine ⟨by omega, fun hpos => ?_⟩
        by_cases ha0 : 0 < a.2.2
        · have := ha.2 ha0; omega
        · have := hr.2 (by omega); omega
    exact hsum_l c.lift hper
  -- Combine all 5 row families and compare with pointwise dual coverage!
  have hQneg_eq : (c.edge.map (·.2.2)).sum * sumW w Q + (c.lift.map (fun t => 3 * t.2.2 * sumW w Q)).sum =
      sunQNeg c * sumW w Q := by
    unfold sunQNeg; rw [sumList_eq, sumList_eq, Nat.add_mul]
    congr 1
    generalize c.lift = ls
    induction ls with
    | nil => simp
    | cons a r ih => simp only [List.map_cons, List.sum_cons, Nat.add_mul]; rw [ih]
  have hsw : ∀ {α : Type} (xs : List α) (g : α → Fin n → Nat),
      (xs.map (fun a => rowSum (g a))).sum = rowSum (fun v => sumList (xs.map (fun a => g a v))) := by
    intro α xs g; unfold rowSum; rw [list_double_count]
    refine lcongS _ _ _ (fun v _ => by dsimp only; rw [sumList_eq, ← lmulS])
  have hLHS_eq :
      (c.miss.map (fun p => rowSum (fun v => if ((L v >>> p.1) &&& 1) == 0 then 3 * p.2 else 0))).sum +
      (c.edge.map (fun t => rowSum (fun v => if (((L v >>> t.1) &&& 1) == 1) && (((L v >>> t.2.1) &&& 1) == 1) then t.2.2 else 0))).sum +
      (c.meet.map (fun t => rowSum (fun v =>
        (if Q v then (if (((L v >>> t.1) &&& 1) == 1) && (((L v >>> t.2.1) &&& 1) == 1) then t.2.2 else 0) + 3 * t.2.2 else
         (if (((L v >>> t.1) &&& 1) == 1) && (((L v >>> t.2.1) &&& 1) == 1) then 3 * t.2.2 else 0))))).sum +
      (c.pair.map (fun p => rowSum (fun v => (if sunBlocked p.1 (L v) then 3 * p.2 else 0) + (if (L v &&& sunPMask p.1) == sunPMask p.1 then p.2 else 0)))).sum +
      (c.lift.map (fun t => rowSum (fun v => if sunBlocked (6 + t.1) (L v) || (((L v >>> t.2.1) &&& 1) == 1) then 3 * t.2.2 else 0))).sum =
      rowSum (fun v => sunMainPos c (L v) + if Q v then sunQPos c (L v) else 0) := by
    rw [hsw, hsw, hsw, hsw, hsw]
    unfold rowSum; rw [← laddS, ← laddS, ← laddS, ← laddS]
    refine lcongS _ _ _ (fun v _ => by
      simp only [sunMainPos, sunQPos]
      have hmeet_v : sumList (c.meet.map (fun t =>
          if Q v then (if (((L v >>> t.1) &&& 1) == 1) && (((L v >>> t.2.1) &&& 1) == 1) then t.2.2 else 0) + 3 * t.2.2
          else (if (((L v >>> t.1) &&& 1) == 1) && (((L v >>> t.2.1) &&& 1) == 1) then 3 * t.2.2 else 0))) =
        sumList (c.meet.map (fun t => if (((L v >>> t.1) &&& 1) == 1) && (((L v >>> t.2.1) &&& 1) == 1) then 3 * t.2.2 else 0)) +
        if Q v then sumList (c.meet.map (fun t => if (((L v >>> t.1) &&& 1) == 1) && (((L v >>> t.2.1) &&& 1) == 1) then t.2.2 else 3 * t.2.2)) else 0 := by
        cases hq : Q v
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        · simp only [↓reduceIte]
          rw [sumList_eq, sumList_eq, sumList_eq, ← laddS]
          refine lcongS _ _ _ (fun t _ => by
            cases (((L v >>> t.1) &&& 1 == 1) && ((L v >>> t.2.1) &&& 1 == 1))
            · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
            · simp only [↓reduceIte]; omega)
      rw [hmeet_v]
      rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add]
      refine congrArg (w v * ·) ?_
      cases Q v
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      · simp only [↓reduceIte]; omega)
  have hcov : c.D * W + sunQNeg c * sumW w Q ≤ rowSum (fun v => sunMainPos c (L v) + if Q v then sunQPos c (L v) else 0) := by
    have hqeq : sunQNeg c * sumW w Q = rowSum (fun v => if Q v then sunQNeg c else 0) := by
      unfold rowSum sumW; rw [← lmulS]; refine lcongS _ _ _ (fun v _ => by
        dsimp only; cases Q v
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_zero]
        · simp only [↓reduceIte, Nat.mul_comm])
    unfold W totalW; rw [hqeq]; unfold rowSum; rw [← lmulS, ← laddS]
    refine list_sum_leS _ _ _ (fun v _ => by
      by_cases hwv : 0 < w v
      · have hr := hrows (L v) (trace6_lt G f v)
        have htf : isTFSun (L v) = true := isTFSun_of_K4Free G w hK4 f hfp hfe v hwv
        have hal : sunAllowed c.cnt (L v) = true := hallw v hwv
        rw [htf] at hr; simp only [Bool.not_true, Bool.false_or] at hr
        unfold checkSunRow at hr
        rw [hal] at hr
        simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
          decide_eq_true_eq, bne_iff_ne] at hr
        dsimp only; rw [Nat.mul_comm c.D (w v), ← Nat.mul_add]
        refine Nat.mul_le_mul_left (w v) ?_
        cases hq : Q v
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact hr.1
        · simp only [↓reduceIte]; have h0 := hQ_bit_zero v hq
          rcases hr.2 with hne | hle
          · exact False.elim (hne h0)
          · omega
      · simp [show w v = 0 by omega])
  have hsval_eq : sunSval c = assocTotal c.miss + (c.meet.map (·.2.2)).sum + assocTotal c.pair + (c.lift.map (·.2.2)).sum := by
    unfold sunSval; rw [sumList_eq, sumList_eq]
  have hup : 3 * rowSum (fun v => sunMainPos c (L v) + if Q v then sunQPos c (L v) else 0) <
      4 * sunSval c * W + 3 * (sunQNeg c * sumW w Q) := by
    rw [← hLHS_eq, ← hQneg_eq]
    have hpa : assocTotal c.pair = (c.pair.map (·.2)).sum := assocTotal_eq c.pair
    have hma : assocTotal c.miss = (c.miss.map (·.2)).sum := assocTotal_eq c.miss
    have hstep_add :
        ∀ (sm se smt sp sl wm wmt wp wl weq : Nat),
          3 * sm ≤ 4 * wm * W → (0 < wm → 3 * sm < 4 * wm * W) →
          3 * smt ≤ 4 * wmt * W → (0 < wmt → 3 * smt < 4 * wmt * W) →
          3 * sp ≤ 4 * wp * W → (0 < wp → 3 * sp < 4 * wp * W) →
          3 * sl ≤ 4 * wl * W + 3 * weq → (0 < wl → 3 * sl < 4 * wl * W + 3 * weq) →
          se ≤ (c.edge.map (·.2.2)).sum * sumW w Q →
          0 < wm + wmt + wp + wl →
          3 * (sm + se + smt + sp + sl) <
            4 * (wm + wmt + wp + wl) * W + 3 * ((c.edge.map (·.2.2)).sum * sumW w Q + weq) := by
      intro sm se smt sp sl wm wmt wp wl weq h1 s1 h2 s2 h3 s3 h4 s4 he hp
      have hdist : 4 * (wm + wmt + wp + wl) * W = 4 * wm * W + 4 * wmt * W + 4 * wp * W + 4 * wl * W := by
        simp only [Nat.mul_add, Nat.add_mul]
      rw [hdist]
      by_cases p1 : 0 < wm
      · have := s1 p1; omega
      · by_cases p2 : 0 < wmt
        · have := s2 p2; omega
        · by_cases p3 : 0 < wp
          · have := s3 p3; omega
          · have := s4 (by omega); omega
    rw [hsval_eq, hma, hpa]
    exact hstep_add _ _ _ _ _ _ _ _ _ _
      hmiss.1 hmiss.2 hmeet.1 hmeet.2 hpair.1 hpair.2 hlift.1 hlift.2
      hedge (by rwa [hsval_eq, hma, hpa] at hs_pos)
  have hbud_W : 4 * sunSval c * W ≤ 3 * (c.D * W) := by
    rw [← Nat.mul_assoc 3 c.D W]; exact Nat.mul_le_mul_right W hs_le
  have h3cov := Nat.mul_le_mul_left 3 hcov
  rw [Nat.mul_add] at h3cov
  have hlt := Nat.lt_of_le_of_lt h3cov hup
  have hbud2 := Nat.add_le_add_right hbud_W (3 * (sunQNeg c * sumW w Q))
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlt hbud2)

private theorem sunPMask_perm_hi : ∀ i : Fin 3, ∀ k : Fin 3,
    (sunPMask (6 + i.val)).testBit (k.val + 3) = true := by decide

private theorem sunPMask_perm_lo : ∀ p : Fin 3, ∀ k : Fin 3,
    (sunPMask (6 + p.val)).testBit k.val = (k == p) := by decide

private theorem sunPMask_hi_lt64 : ∀ i : Fin 3, sunPMask (6 + i.val) < 64 := by decide

/-- Main Section 2.2 theorem: in a simple weighted K4-free graph with
    `9*|X| + 3*|Y| < 4*|V|` and maximum independent set `Q`, no triangle
    outside `Q` has all three edges sharing a common neighbor in `Q`. -/
theorem red_triangle_free {n : Nat} (G : Rel n) (hs : Simple G) (w : Fin n → Nat)
    (hw : 0 < totalW w)
    (hK4 : ∀ a b c d, 0 < w a → 0 < w b → 0 < w c → 0 < w d →
      G a b → G a c → G a d → G b c → G b d → G c d → False)
    (hstrict : ∀ X Y : BSet n, Eligible G w X Y → 9 * sumW w X + 3 * sumW w Y < 4 * totalW w)
    (Q : BSet n) (hQpos : ∀ v, Q v = true → 0 < w v) (hQind : IsIndep G Q)
    (hQmax : ∀ I : BSet n, (∀ v, I v = true → 0 < w v) → IsIndep G I → sumW w I ≤ sumW w Q)
    (v0 v1 v2 : Fin n) (hp0 : 0 < w v0) (hp1 : 0 < w v1) (hp2 : 0 < w v2)
    (hQ0 : Q v0 = false) (hQ1 : Q v1 = false) (hQ2 : Q v2 = false)
    (e01 : G v0 v1) (e02 : G v0 v2) (e12 : G v1 v2)
    (w0 w1 w2 : Fin n) (hq0 : Q w0 = true) (hq1 : Q w1 = true) (hq2 : Q w2 = true)
    (hw01 : G w0 v1) (hw02 : G w0 v2) (hw10 : G w1 v0) (hw12 : G w1 v2)
    (hw20 : G w2 v0) (hw21 : G w2 v1) : False := by
  let run_perm (a0 a1 a2 b0 b1 b2 : Fin n)
      (pa0 : 0 < w a0) (pa1 : 0 < w a1) (pa2 : 0 < w a2)
      (qa0 : Q a0 = false) (qa1 : Q a1 = false) (qa2 : Q a2 = false)
      (ea01 : G a0 a1) (ea02 : G a0 a2) (ea12 : G a1 a2)
      (qb0 : Q b0 = true) (qb1 : Q b1 = true) (qb2 : Q b2 = true)
      (hb01 : G b0 a1) (hb02 : G b0 a2) (hb10 : G b1 a0) (hb12 : G b1 a2)
      (hb20 : G b2 a0) (hb21 : G b2 a1) :
      let f : Fin 6 → Fin n := fun i =>
        match i.val with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => b0 | 4 => b1 | _ => b2
      let hasB (i : Nat) : Prop := ∃ z, 0 < w z ∧ trace6 G f z = sunPMask (6 + i)
      (¬ hasB 0 ∧ ¬ hasB 1 ∧ ¬ hasB 2 → False) ∧
      (hasB 0 ∧ ¬ hasB 1 ∧ ¬ hasB 2 → False) ∧
      (hasB 0 ∧ hasB 1 → False) := by
    intro f hasB
    have hfp : ∀ i : Fin 6, 0 < w (f i) := fun i => by
      match i with
      | ⟨0, _⟩ => exact pa0 | ⟨1, _⟩ => exact pa1 | ⟨2, _⟩ => exact pa2
      | ⟨3, _⟩ => exact hQpos b0 qb0 | ⟨4, _⟩ => exact hQpos b1 qb1 | ⟨5, _⟩ => exact hQpos b2 qb2
    have hfe : ∀ i j : Fin 6, sunAdjB i.val j.val = true → G (f i) (f j) := by
      rintro ⟨iv, hi⟩ ⟨jv, hj⟩ hij
      have hiv : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 ∨ iv = 4 ∨ iv = 5 := by omega
      have hjv : jv = 0 ∨ jv = 1 ∨ jv = 2 ∨ jv = 3 ∨ jv = 4 ∨ jv = 5 := by omega
      rcases hiv with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hjv with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact ea01 | exact hs.2 _ _ ea01 | exact ea02 | exact hs.2 _ _ ea02
        | exact ea12 | exact hs.2 _ _ ea12 | exact hb01 | exact hs.2 _ _ hb01
        | exact hb02 | exact hs.2 _ _ hb02 | exact hb10 | exact hs.2 _ _ hb10
        | exact hb12 | exact hs.2 _ _ hb12 | exact hb20 | exact hs.2 _ _ hb20
        | exact hb21 | exact hs.2 _ _ hb21 | cases hij
    have hfQ : ∀ i : Fin 6, Q (f i) = true ↔ 3 ≤ i.val := fun i => by
      match i with
      | ⟨0, _⟩ => exact ⟨(fun h => by change Q a0 = true at h; rw [qa0] at h; cases h), (fun h => by change 3 ≤ 0 at h; omega)⟩
      | ⟨1, _⟩ => exact ⟨(fun h => by change Q a1 = true at h; rw [qa1] at h; cases h), (fun h => by change 3 ≤ 1 at h; omega)⟩
      | ⟨2, _⟩ => exact ⟨(fun h => by change Q a2 = true at h; rw [qa2] at h; cases h), (fun h => by change 3 ≤ 2 at h; omega)⟩
      | ⟨3, _⟩ => exact ⟨(fun _ => Nat.le_refl 3), (fun _ => qb0)⟩
      | ⟨4, _⟩ => exact ⟨(fun _ => Nat.le_succ 3), (fun _ => qb1)⟩
      | ⟨5, _⟩ => exact ⟨(fun _ => Nat.le_succ_of_le (Nat.le_succ 3)), (fun _ => qb2)⟩
    refine ⟨fun ⟨h0, h1, h2⟩ => ?_, fun ⟨h0, h1, h2⟩ => ?_, fun ⟨h0, h1⟩ => ?_⟩
    · exact sun_cert_sound G hs w hw hK4 hstrict Q hQpos hQind hQmax f hfp hfe hfQ sunCert_0 sunCert_0_ok
        (by decide) (fun v hwv => by
          change ((trace6 G f v != 57 && trace6 G f v != 58) && trace6 G f v != 60) = true
          simp only [Bool.and_eq_true, bne_iff_ne]
          exact ⟨⟨fun e => h0 ⟨v, hwv, e⟩, fun e => h1 ⟨v, hwv, e⟩⟩, fun e => h2 ⟨v, hwv, e⟩⟩)
        (fun i hi => by simp [sunCert_0] at hi)
    · exact sun_cert_sound G hs w hw hK4 hstrict Q hQpos hQind hQmax f hfp hfe hfQ sunCert_1 sunCert_1_ok
        (by decide) (fun v hwv => by
          change (trace6 G f v != 58 && trace6 G f v != 60) = true
          simp only [Bool.and_eq_true, bne_iff_ne]
          exact ⟨fun e => h1 ⟨v, hwv, e⟩, fun e => h2 ⟨v, hwv, e⟩⟩)
        (fun i hi => by
          have : i = 0 := by change i < 1 at hi; omega
          subst this; exact h0)
    · exact sun_cert_sound G hs w hw hK4 hstrict Q hQpos hQind hQmax f hfp hfe hfQ sunCert_2 sunCert_2_ok
        (by decide) (fun _ _ => rfl)
        (fun i hi => by
          have : i = 0 ∨ i = 1 := by change i < 2 at hi; omega
          rcases this with rfl | rfl
          · exact h0
          · exact h1)
  let mkF (a0 a1 a2 b0 b1 b2 : Fin n) : Fin 6 → Fin n := fun i =>
    match i.val with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => b0 | 4 => b1 | _ => b2
  let h0 : Prop := ∃ z, 0 < w z ∧ trace6 G (mkF v0 v1 v2 w0 w1 w2) z = 57
  let h1 : Prop := ∃ z, 0 < w z ∧ trace6 G (mkF v0 v1 v2 w0 w1 w2) z = 58
  let h2 : Prop := ∃ z, 0 < w z ∧ trace6 G (mkF v0 v1 v2 w0 w1 w2) z = 60
  have hperm_tr : ∀ (p0 p1 p2 : Fin 3) (f1 f2 : Fin 6 → Fin n),
      p0 ≠ p1 → p0 ≠ p2 → p1 ≠ p2 →
      (∀ z : Fin n, ∀ j : Fin 3, adjB G z (f1 ⟨j.val, by omega⟩) = adjB G z (f2 ⟨(match j.val with | 0 => p0.val | 1 => p1.val | _ => p2.val), by
        match j with | ⟨0, _⟩ => exact Nat.lt_trans p0.isLt (by decide) | ⟨1, _⟩ => exact Nat.lt_trans p1.isLt (by decide) | ⟨2, _⟩ => exact Nat.lt_trans p2.isLt (by decide)⟩)) →
      (∀ z : Fin n, ∀ j : Fin 3, adjB G z (f1 ⟨j.val + 3, by omega⟩) = adjB G z (f2 ⟨(match j.val with | 0 => p0.val | 1 => p1.val | _ => p2.val) + 3, by
        match j with | ⟨0, _⟩ => exact Nat.add_lt_add_right p0.isLt 3 | ⟨1, _⟩ => exact Nat.add_lt_add_right p1.isLt 3 | ⟨2, _⟩ => exact Nat.add_lt_add_right p2.isLt 3⟩)) →
      ∀ (i : Fin 3) (z : Fin n),
        trace6 G f2 z = sunPMask (6 + (match i.val with | 0 => p0.val | 1 => p1.val | _ => p2.val)) →
        trace6 G f1 z = sunPMask (6 + i.val) := by
    intro p0 p1 p2 f1 f2 h01 h02 h12 hj hw' i z hz
    apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < 6
    · have ht : ∀ x m, (((x >>> m) &&& 1) == 1) = x.testBit m := fun x m => by simp [Nat.testBit, Nat.and_comm]
      rw [← ht _ k, ← ht _ k, trace6_bit G f1 z ⟨k, hk⟩]
      by_cases hk3 : k < 3
      · have hk012 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases i with ⟨iv, hi⟩
        have hi012 : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
        rcases hk012 with rfl | rfl | rfl
        · rw [show adjB G z (f1 ⟨0, hk⟩) = adjB G z (f2 ⟨p0.val, Nat.lt_trans p0.isLt (by decide)⟩) from by exact hj z ⟨0, by decide⟩,
            ← trace6_bit G f2 z ⟨p0.val, Nat.lt_trans p0.isLt (by decide)⟩, hz, ht, ht]
          rcases hi012 with rfl | rfl | rfl
          · exact (sunPMask_perm_lo p0 p0).trans ((by simp : (p0 == p0) = ((0 : Fin 3) == 0)).trans (sunPMask_perm_lo 0 0).symm)
          · exact (sunPMask_perm_lo p1 p0).trans ((by simp [Fin.ext_iff] at h01 ⊢; exact h01 : (p0 == p1) = ((0 : Fin 3) == 1)).trans (sunPMask_perm_lo 1 0).symm)
          · exact (sunPMask_perm_lo p2 p0).trans ((by simp [Fin.ext_iff] at h02 ⊢; exact h02 : (p0 == p2) = ((0 : Fin 3) == 2)).trans (sunPMask_perm_lo 2 0).symm)
        · rw [show adjB G z (f1 ⟨1, hk⟩) = adjB G z (f2 ⟨p1.val, Nat.lt_trans p1.isLt (by decide)⟩) from by exact hj z ⟨1, by decide⟩,
            ← trace6_bit G f2 z ⟨p1.val, Nat.lt_trans p1.isLt (by decide)⟩, hz, ht, ht]
          rcases hi012 with rfl | rfl | rfl
          · exact (sunPMask_perm_lo p0 p1).trans ((by simp [Fin.ext_iff] at h01 ⊢; exact Ne.symm h01 : (p1 == p0) = ((1 : Fin 3) == 0)).trans (sunPMask_perm_lo 0 1).symm)
          · exact (sunPMask_perm_lo p1 p1).trans ((by simp : (p1 == p1) = ((1 : Fin 3) == 1)).trans (sunPMask_perm_lo 1 1).symm)
          · exact (sunPMask_perm_lo p2 p1).trans ((by simp [Fin.ext_iff] at h12 ⊢; exact h12 : (p1 == p2) = ((1 : Fin 3) == 2)).trans (sunPMask_perm_lo 2 1).symm)
        · rw [show adjB G z (f1 ⟨2, hk⟩) = adjB G z (f2 ⟨p2.val, Nat.lt_trans p2.isLt (by decide)⟩) from by exact hj z ⟨2, by decide⟩,
            ← trace6_bit G f2 z ⟨p2.val, Nat.lt_trans p2.isLt (by decide)⟩, hz, ht, ht]
          rcases hi012 with rfl | rfl | rfl
          · exact (sunPMask_perm_lo p0 p2).trans ((by simp [Fin.ext_iff] at h02 ⊢; exact Ne.symm h02 : (p2 == p0) = ((2 : Fin 3) == 0)).trans (sunPMask_perm_lo 0 2).symm)
          · exact (sunPMask_perm_lo p1 p2).trans ((by simp [Fin.ext_iff] at h12 ⊢; exact Ne.symm h12 : (p2 == p1) = ((2 : Fin 3) == 1)).trans (sunPMask_perm_lo 1 2).symm)
          · exact (sunPMask_perm_lo p2 p2).trans ((by simp : (p2 == p2) = ((2 : Fin 3) == 2)).trans (sunPMask_perm_lo 2 2).symm)
      · rcases i with ⟨iv, hi⟩
        have hi012 : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
        have hk345 : k = 3 ∨ k = 4 ∨ k = 5 := by omega
        rcases hk345 with rfl | rfl | rfl
        · rw [show adjB G z (f1 ⟨3, hk⟩) = adjB G z (f2 ⟨p0.val + 3, Nat.add_lt_add_right p0.isLt 3⟩) from by exact hw' z ⟨0, by decide⟩,
            ← trace6_bit G f2 z ⟨p0.val + 3, Nat.add_lt_add_right p0.isLt 3⟩, hz, ht, ht]
          rcases hi012 with rfl | rfl | rfl <;> dsimp
          · exact (sunPMask_perm_hi p0 p0).trans (sunPMask_perm_hi 0 0).symm
          · exact (sunPMask_perm_hi p1 p0).trans (sunPMask_perm_hi 1 0).symm
          · exact (sunPMask_perm_hi p2 p0).trans (sunPMask_perm_hi 2 0).symm
        · rw [show adjB G z (f1 ⟨4, hk⟩) = adjB G z (f2 ⟨p1.val + 3, Nat.add_lt_add_right p1.isLt 3⟩) from by exact hw' z ⟨1, by decide⟩,
            ← trace6_bit G f2 z ⟨p1.val + 3, Nat.add_lt_add_right p1.isLt 3⟩, hz, ht, ht]
          rcases hi012 with rfl | rfl | rfl <;> dsimp
          · exact (sunPMask_perm_hi p0 p1).trans (sunPMask_perm_hi 0 1).symm
          · exact (sunPMask_perm_hi p1 p1).trans (sunPMask_perm_hi 1 1).symm
          · exact (sunPMask_perm_hi p2 p1).trans (sunPMask_perm_hi 2 1).symm
        · rw [show adjB G z (f1 ⟨5, hk⟩) = adjB G z (f2 ⟨p2.val + 3, Nat.add_lt_add_right p2.isLt 3⟩) from by exact hw' z ⟨2, by decide⟩,
            ← trace6_bit G f2 z ⟨p2.val + 3, Nat.add_lt_add_right p2.isLt 3⟩, hz, ht, ht]
          rcases hi012 with rfl | rfl | rfl <;> dsimp
          · exact (sunPMask_perm_hi p0 p2).trans (sunPMask_perm_hi 0 2).symm
          · exact (sunPMask_perm_hi p1 p2).trans (sunPMask_perm_hi 1 2).symm
          · exact (sunPMask_perm_hi p2 p2).trans (sunPMask_perm_hi 2 2).symm
    · have h1' : trace6 G f1 z < 2 ^ k := Nat.lt_of_lt_of_le (trace6_lt G f1 z) (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt hk))
      have h2' : sunPMask (6 + i.val) < 2 ^ k := Nat.lt_of_lt_of_le (sunPMask_hi_lt64 i) (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt hk))
      rw [Nat.testBit_lt_two_pow h1', Nat.testBit_lt_two_pow h2']
  by_cases c0 : h0 <;> by_cases c1 : h1 <;> by_cases c2 : h2
  · exact (run_perm v0 v1 v2 w0 w1 w2 hp0 hp1 hp2 hQ0 hQ1 hQ2 e01 e02 e12 hq0 hq1 hq2 hw01 hw02 hw10 hw12 hw20 hw21).2.2 ⟨c0, c1⟩
  · exact (run_perm v0 v1 v2 w0 w1 w2 hp0 hp1 hp2 hQ0 hQ1 hQ2 e01 e02 e12 hq0 hq1 hq2 hw01 hw02 hw10 hw12 hw20 hw21).2.2 ⟨c0, c1⟩
  · obtain ⟨z0, hz0p, hz0⟩ := c0
    obtain ⟨z2, hz2p, hz2⟩ := c2
    refine (run_perm v0 v2 v1 w0 w2 w1 hp0 hp2 hp1 hQ0 hQ2 hQ1 e02 e01 (hs.2 _ _ e12) hq0 hq2 hq1 hw02 hw01 hw20 hw21 hw10 hw12).2.2
      ⟨⟨z0, hz0p, hperm_tr 0 2 1 (mkF v0 v2 v1 w0 w2 w1) (mkF v0 v1 v2 w0 w1 w2) (by decide) (by decide) (by decide) (fun z j => by match j with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl) (fun z j => by match j with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl) 0 z0 hz0⟩,
       ⟨z2, hz2p, hperm_tr 0 2 1 (mkF v0 v2 v1 w0 w2 w1) (mkF v0 v1 v2 w0 w1 w2) (by decide) (by decide) (by decide) (fun z j => by match j with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl) (fun z j => by match j with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl) 1 z2 hz2⟩⟩
  · exact (run_perm v0 v1 v2 w0 w1 w2 hp0 hp1 hp2 hQ0 hQ1 hQ2 e01 e02 e12 hq0 hq1 hq2 hw01 hw02 hw10 hw12 hw20 hw21).2.1 ⟨c0, c1, c2⟩
  · obtain ⟨z1, hz1p, hz1⟩ := c1
    obtain ⟨z2, hz2p, hz2⟩ := c2
    refine (run_perm v1 v2 v0 w1 w2 w0 hp1 hp2 hp0 hQ1 hQ2 hQ0 e12 (hs.2 _ _ e01) (hs.2 _ _ e02) hq1 hq2 hq0 hw12 hw10 hw21 hw20 hw01 hw02).2.2
      ⟨⟨z1, hz1p, hperm_tr 1 2 0 (mkF v1 v2 v0 w1 w2 w0) (mkF v0 v1 v2 w0 w1 w2) (by decide) (by decide) (by decide) (fun z j => by match j with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl) (fun z j => by match j with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl) 0 z1 hz1⟩,
       ⟨z2, hz2p, hperm_tr 1 2 0 (mkF v1 v2 v0 w1 w2 w0) (mkF v0 v1 v2 w0 w1 w2) (by decide) (by decide) (by decide) (fun z j => by match j with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl) (fun z j => by match j with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl) 1 z2 hz2⟩⟩
  · obtain ⟨z1, hz1p, hz1⟩ := c1
    refine (run_perm v1 v0 v2 w1 w0 w2 hp1 hp0 hp2 hQ1 hQ0 hQ2 (hs.2 _ _ e01) e12 e02 hq1 hq0 hq2 hw10 hw12 hw01 hw02 hw21 hw20).2.1
      ⟨⟨z1, hz1p, hperm_tr 1 0 2 (mkF v1 v0 v2 w1 w0 w2) (mkF v0 v1 v2 w0 w1 w2) (by decide) (by decide) (by decide) (fun z j => by match j with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl) (fun z j => by match j with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl) 0 z1 hz1⟩,
       fun ⟨z, hzp, hz⟩ => c0 ⟨z, hzp, hperm_tr 1 0 2 (mkF v0 v1 v2 w0 w1 w2) (mkF v1 v0 v2 w1 w0 w2) (by decide) (by decide) (by decide) (fun z j => by match j with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl) (fun z j => by match j with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl) 0 z hz⟩,
       fun ⟨z, hzp, hz⟩ => c2 ⟨z, hzp, hperm_tr 1 0 2 (mkF v0 v1 v2 w0 w1 w2) (mkF v1 v0 v2 w1 w0 w2) (by decide) (by decide) (by decide) (fun z j => by match j with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl) (fun z j => by match j with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl) 2 z hz⟩⟩
  · obtain ⟨z2, hz2p, hz2⟩ := c2
    refine (run_perm v2 v0 v1 w2 w0 w1 hp2 hp0 hp1 hQ2 hQ0 hQ1 (hs.2 _ _ e02) (hs.2 _ _ e12) e01 hq2 hq0 hq1 hw20 hw21 hw02 hw01 hw12 hw10).2.1
      ⟨⟨z2, hz2p, hperm_tr 2 0 1 (mkF v2 v0 v1 w2 w0 w1) (mkF v0 v1 v2 w0 w1 w2) (by decide) (by decide) (by decide) (fun z j => by match j with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl) (fun z j => by match j with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl) 0 z2 hz2⟩,
       fun ⟨z, hzp, hz⟩ => c0 ⟨z, hzp, hperm_tr 1 2 0 (mkF v0 v1 v2 w0 w1 w2) (mkF v2 v0 v1 w2 w0 w1) (by decide) (by decide) (by decide) (fun z j => by match j with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl) (fun z j => by match j with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl) 0 z hz⟩,
       fun ⟨z, hzp, hz⟩ => c1 ⟨z, hzp, hperm_tr 1 2 0 (mkF v0 v1 v2 w0 w1 w2) (mkF v2 v0 v1 w2 w0 w1) (by decide) (by decide) (by decide) (fun z j => by match j with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl) (fun z j => by match j with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl) 1 z hz⟩⟩
  · exact (run_perm v0 v1 v2 w0 w1 w2 hp0 hp1 hp2 hQ0 hQ1 hQ2 e01 e02 e12 hq0 hq1 hq2 hw01 hw02 hw10 hw12 hw20 hw21).1 ⟨c0, c1, c2⟩

end SunSection
end BrandtK5
