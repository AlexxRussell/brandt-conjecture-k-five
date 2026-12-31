module
public import BrandtK5.Anti7Data

/-! Soundness of the 20 kernel-verified anti-C7 certificates: no simple
    weighted K4-free graph with `9*|X| + 3*|Y| < 4*|V|` admits an edge-preserving
    homomorphism from the complement of C7 (Section 2.1). Pure `Init`. -/
@[expose] public section
namespace BrandtK5

section Anti7Sound

private theorem lcong {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x = g x) : (xs.map f).sum = (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons a r ih =>
    simp only [List.map_cons, List.sum_cons, h a List.mem_cons_self,
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem ladd {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a r ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem lmul {α : Type} (xs : List α) (c : Nat) (f : α → Nat) :
    (xs.map (fun x => c * f x)).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a r ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

private theorem lzero {α : Type} (xs : List α) : (xs.map (fun _ => (0 : Nat))).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons _ r ih => simp [ih]

private theorem list_sum_map_le' {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    simp only [List.map_cons, List.sum_cons]
    have := h a List.mem_cons_self
    have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx)); omega

private theorem ldc {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    (xs.map (fun x => (ys.map (fun y => f x y)).sum)).sum =
    (ys.map (fun y => (xs.map (fun x => f x y)).sum)).sum :=
  list_double_count xs ys f

private theorem sumList_eq_sum (xs : List Nat) : sumList xs = xs.sum := by
  induction xs with
  | nil => rfl
  | cons a r ih => simp [sumList, ih]

private theorem assocTotal_eq_sum (xs : List (Nat × Nat)) :
    assocTotal xs = (xs.map (·.2)).sum := by
  induction xs with
  | nil => rfl
  | cons p r ih => simp [assocTotal, ih]

private theorem assocSum_eq_sum (xs : List (Nat × Nat)) (k : Nat) :
    assocSum xs k = (xs.map (fun p => if p.1 == k then p.2 else 0)).sum := by
  induction xs with
  | nil => rfl
  | cons p r ih => simp [assocSum, ih]

theorem bit_test_fold (bs : Nat → Bool) : ∀ (xs : List Nat) (i : Nat),
    xs.Nodup →
    (((xs.foldl (fun acc j => if bs j then acc ||| (1 <<< j) else acc) 0) >>> i) &&& 1 == 1) =
    (xs.contains i && bs i) := by
  intro xs i hnd
  have htest_eq : ∀ x k : Nat, (((x >>> k) &&& 1) == 1) = x.testBit k := fun x k => by
    simp [Nat.testBit, Nat.and_comm]
  have aux : ∀ (l : List Nat) (init : Nat), l.Nodup →
      (((l.foldl (fun acc j => if bs j then acc ||| (1 <<< j) else acc) init) >>> i) &&& 1 == 1) =
      (((init >>> i) &&& 1 == 1) || (l.contains i && bs i)) := by
    intro l; induction l with
    | nil => intro init _; simp
    | cons a r ih =>
      intro init hnd'
      rw [List.nodup_cons] at hnd'
      have := ih (if bs a then init ||| (1 <<< a) else init) hnd'.2
      simp only [List.foldl_cons, this, List.contains_cons]
      have hbit : ∀ x, (((x ||| (1 <<< a)) >>> i) &&& 1 == 1) = (((x >>> i) &&& 1 == 1) || (a == i)) := by
        intro x
        rw [htest_eq, htest_eq, Nat.testBit_or, Nat.testBit_shiftLeft]
        have h1 : (decide (a ≤ i) && Nat.testBit 1 (i - a)) = (a == i) := by
          by_cases hle : a ≤ i
          · rw [decide_eq_true hle, Bool.true_and]
            have hone : Nat.testBit 1 (i - a) = decide (i - a = 0) := by
              cases hk : i - a with
              | zero => decide
              | succ k =>
                have hlt : 1 < 2 ^ (k + 1) := Nat.one_lt_pow (Nat.succ_ne_zero k) (by omega)
                simp [Nat.testBit_lt_two_pow hlt]
            rw [hone]
            by_cases he : a = i
            · subst he; simp
            · have hne : i - a ≠ 0 := by omega
              simp [hne, beq_false_of_ne he]
          · have hne : a ≠ i := by omega
            simp [hle, beq_false_of_ne hne]
        rw [h1]
      cases hb : bs a
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hia : i = a
        · subst hia; simp [hb]
        · simp [beq_false_of_ne hia]
      · simp only [↓reduceIte, hbit]
        by_cases hia : i = a
        · subst hia; simp [hb]
        · have hne : (a == i) = false := beq_false_of_ne (fun e => hia e.symm)
          have hne2 : (i == a) = false := beq_false_of_ne hia
          simp [hne, hne2]
  have h0 := aux xs 0 hnd
  have hz : ((0 >>> i) &&& 1 == 1) = false := by simp
  rw [hz, Bool.false_or] at h0
  exact h0

theorem mask_bit_zero_iff (x i : Nat) :
    (((x >>> i) &&& 1) == 0) = !(((x >>> i) &&& 1) == 1) := by
  have hlt : (x >>> i) &&& 1 < 2 := by
    have := Nat.and_le_right (n := x >>> i) (m := 1); omega
  have : (x >>> i) &&& 1 = 0 ∨ (x >>> i) &&& 1 = 1 := by omega
  rcases this with h | h <;> simp [h]

theorem fold_or_lt_pow (bs : Nat → Bool) (m : Nat) :
    ∀ (xs : List Nat) (init : Nat), (∀ i ∈ xs, i < m) → init < 2 ^ m →
      xs.foldl (fun acc i => if bs i then acc ||| (1 <<< i) else acc) init < 2 ^ m := by
  intro xs; induction xs with
  | nil => intro init _ hi; exact hi
  | cons a r ih =>
    intro init ha hi
    have ham := ha a List.mem_cons_self
    refine ih _ (fun x hx => ha x (List.mem_cons_of_mem _ hx)) ?_
    dsimp only
    cases hb : bs a
    · exact hi
    · have h1 : 1 <<< a < 2 ^ m := by
        rw [Nat.shiftLeft_eq, Nat.one_mul]
        exact Nat.pow_lt_pow_right (by omega) ham
      simp only [↓reduceIte]
      exact Nat.or_lt_two_pow hi h1

/-- Compute the 7-bit adjacency mask of `v` against `f : Fin 7 → Fin n`. -/
noncomputable def trace7 {n : Nat} (G : Rel n) (f : Fin 7 → Fin n) (v : Fin n) : Nat :=
  (List.range 7).foldl (fun acc i =>
    if h : i < 7 then (if adjB G v (f ⟨i, h⟩) then acc ||| (1 <<< i) else acc) else acc) 0

theorem trace7_lt {n : Nat} (G : Rel n) (f : Fin 7 → Fin n) (v : Fin n) :
    trace7 G f v < 128 := by
  let bs : Nat → Bool := fun j => if h : j < 7 then adjB G v (f ⟨j, h⟩) else false
  have h1 : trace7 G f v = (List.range 7).foldl (fun acc j => if bs j then acc ||| (1 <<< j) else acc) 0 := by
    unfold trace7
    have aux : ∀ (xs : List Nat) (init : Nat),
        xs.foldl (fun acc j => if h : j < 7 then (if adjB G v (f ⟨j, h⟩) then acc ||| (1 <<< j) else acc) else acc) init =
        xs.foldl (fun acc j => if bs j then acc ||| (1 <<< j) else acc) init := by
      intro xs; induction xs with
      | nil => intro init; rfl
      | cons a r ih =>
        intro init; simp only [List.foldl_cons]
        have he : (if h : a < 7 then (if adjB G v (f ⟨a, h⟩) then init ||| (1 <<< a) else init) else init) =
            (if bs a then init ||| (1 <<< a) else init) := by
          by_cases ha : a < 7 <;> simp [bs, ha]
        rw [he]; exact ih _
    exact aux (List.range 7) 0
  rw [h1]
  exact fold_or_lt_pow bs 7 (List.range 7) 0 (fun i hi => List.mem_range.mp hi) (by decide)

theorem trace7_bit {n : Nat} (G : Rel n) (f : Fin 7 → Fin n) (v : Fin n) (i : Fin 7) :
    (((trace7 G f v >>> i.val) &&& 1) == 1) = adjB G v (f i) := by
  let bs : Nat → Bool := fun j => if h : j < 7 then adjB G v (f ⟨j, h⟩) else false
  have h1 : trace7 G f v = (List.range 7).foldl (fun acc j => if bs j then acc ||| (1 <<< j) else acc) 0 := by
    unfold trace7
    have aux : ∀ (xs : List Nat) (init : Nat),
        xs.foldl (fun acc j => if h : j < 7 then (if adjB G v (f ⟨j, h⟩) then acc ||| (1 <<< j) else acc) else acc) init =
        xs.foldl (fun acc j => if bs j then acc ||| (1 <<< j) else acc) init := by
      intro xs; induction xs with
      | nil => intro init; rfl
      | cons a r ih =>
        intro init; simp only [List.foldl_cons]
        have he : (if h : a < 7 then (if adjB G v (f ⟨a, h⟩) then init ||| (1 <<< a) else init) else init) =
            (if bs a then init ||| (1 <<< a) else init) := by
          by_cases ha : a < 7 <;> simp [bs, ha]
        rw [he]; exact ih _
    exact aux (List.range 7) 0
  rw [h1, bit_test_fold bs (List.range 7) i.val List.nodup_range]
  have hmem : (List.range 7).contains i.val = true := by simp [List.contains_eq_mem, List.mem_range, i.isLt]
  rw [hmem, Bool.true_and]
  simp [bs, i.isLt]

private theorem anti7_c03 : ∀ i : Fin 7, anti7AdjB i.val ((i.val + 3) % 7) = true := by decide
private theorem anti7_c05 : ∀ i : Fin 7, anti7AdjB i.val ((i.val + 5) % 7) = true := by decide
private theorem anti7_c13 : ∀ i : Fin 7, anti7AdjB ((i.val + 1) % 7) ((i.val + 3) % 7) = true := by decide
private theorem anti7_c15 : ∀ i : Fin 7, anti7AdjB ((i.val + 1) % 7) ((i.val + 5) % 7) = true := by decide
private theorem anti7_c35 : ∀ i : Fin 7, anti7AdjB ((i.val + 3) % 7) ((i.val + 5) % 7) = true := by decide
private theorem anti7_c02 : ∀ i : Fin 7, anti7AdjB i.val ((i.val + 2) % 7) = true := by decide
private theorem anti7_c04 : ∀ i : Fin 7, anti7AdjB i.val ((i.val + 4) % 7) = true := by decide
private theorem anti7_c24 : ∀ i : Fin 7, anti7AdjB ((i.val + 2) % 7) ((i.val + 4) % 7) = true := by decide
private theorem anti7_nonadj_consec : ∀ i j : Fin 7, i ≠ j → anti7AdjB i.val j.val = false →
    j = ⟨(i.val + 1) % 7, Nat.mod_lt _ (by omega)⟩ ∨ i = ⟨(j.val + 1) % 7, Nat.mod_lt _ (by omega)⟩ := by decide
private theorem anti7_A_lt : ∀ k : Fin 7, A7Mask k.val < 128 := by decide
private theorem anti7_B_lt : ∀ k : Fin 7, B7Mask k.val < 128 := by decide
private theorem anti7_rot_adj : ∀ r i j : Fin 7, anti7AdjB i.val j.val = true →
    anti7AdjB ((i.val + 7 - r.val) % 7) ((j.val + 7 - r.val) % 7) = true := by
  intro r i j h
  unfold anti7AdjB at h ⊢
  have hd : ((i.val + 7 - r.val) % 7 + 7 - (j.val + 7 - r.val) % 7) % 7 = (i.val + 7 - j.val) % 7 := by omega
  rwa [hd]
private theorem anti7_rot_inv : ∀ r k : Fin 7, ((k.val + r.val) % 7 + 7 - r.val) % 7 = k.val := by
  intro r k; omega

/-- Any edge-preserving map of anti-C7 into a simple graph with no K4 on its image is induced. -/
theorem anti7_hom_induced {n : Nat} (G : Rel n) (hs : Simple G)
    (f : Fin 7 → Fin n)
    (hK4 : ∀ a b c d : Fin 7,
      G (f a) (f b) → G (f a) (f c) → G (f a) (f d) →
      G (f b) (f c) → G (f b) (f d) → G (f c) (f d) → False)
    (hfe : ∀ i j : Fin 7, anti7AdjB i.val j.val = true → G (f i) (f j)) :
    ∀ i j : Fin 7, G (f i) (f j) ↔ anti7AdjB i.val j.val = true := by
  have hconsec_noE : ∀ i : Fin 7, ¬ G (f i) (f ⟨(i.val + 1) % 7, Nat.mod_lt _ (by omega)⟩) := by
    intro i h
    let i1 : Fin 7 := ⟨(i.val + 1) % 7, Nat.mod_lt _ (by omega)⟩
    let i3 : Fin 7 := ⟨(i.val + 3) % 7, Nat.mod_lt _ (by omega)⟩
    let i5 : Fin 7 := ⟨(i.val + 5) % 7, Nat.mod_lt _ (by omega)⟩
    exact hK4 i i1 i3 i5 h (hfe _ _ (anti7_c03 i)) (hfe _ _ (anti7_c05 i))
      (hfe _ _ (anti7_c13 i)) (hfe _ _ (anti7_c15 i)) (hfe _ _ (anti7_c35 i))
  intro i j
  refine ⟨fun hG => Classical.byContradiction (fun ha => ?_), hfe i j⟩
  by_cases heq : i = j
  · exact hs.1 (f i) (heq ▸ hG)
  · have haf : anti7AdjB i.val j.val = false := by cases h : anti7AdjB i.val j.val <;> simp_all
    rcases anti7_nonadj_consec i j heq haf with rfl | rfl
    · exact hconsec_noE i hG
    · exact hconsec_noE j (hs.2 _ _ hG)

private theorem bit_eq_testBit (x k : Nat) : (((x >>> k) &&& 1) == 1) = x.testBit k := by
  simp [Nat.testBit, Nat.and_comm]

private theorem testBit_one_pow (a k : Nat) : (1 <<< a).testBit k = decide (k = a) := by
  rw [Nat.testBit_shiftLeft]
  by_cases hle : a ≤ k
  · rw [decide_eq_true hle, Bool.true_and]
    cases hk : k - a with
    | zero =>
      have : k = a := by omega
      simp [this]
    | succ m =>
      have : k ≠ a := by omega
      simp [this, Nat.testBit_lt_two_pow (Nat.one_lt_pow (Nat.succ_ne_zero m) (by omega))]
  · have : k ≠ a := by omega
    simp [hle, this]

private theorem and_pair_mask_iff (y a b : Nat) :
    ((y &&& ((1 <<< a) ||| (1 <<< b))) == ((1 <<< a) ||| (1 <<< b))) = true ↔
    y.testBit a = true ∧ y.testBit b = true := by
  rw [beq_iff_eq]
  constructor
  · intro h
    constructor
    · have := congrArg (fun z => z.testBit a) h
      simp only [Nat.testBit_and, Nat.testBit_or, testBit_one_pow, decide_true, Bool.true_or, Bool.and_true] at this
      exact this
    · have := congrArg (fun z => z.testBit b) h
      simp only [Nat.testBit_and, Nat.testBit_or, testBit_one_pow, decide_true, Bool.or_true, Bool.and_true] at this
      exact this
  · rintro ⟨ha, hb⟩
    apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_and, Nat.testBit_or, testBit_one_pow]
    by_cases hka : k = a
    · subst hka; simp [ha]
    · by_cases hkb : k = b
      · subst hkb; simp [hb]
      · simp [hka, hkb]

private theorem and_tri_mask_iff (y a b c : Nat) :
    ((y &&& ((1 <<< a) ||| (1 <<< b) ||| (1 <<< c))) == ((1 <<< a) ||| (1 <<< b) ||| (1 <<< c))) = true ↔
    y.testBit a = true ∧ y.testBit b = true ∧ y.testBit c = true := by
  rw [beq_iff_eq]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · have := congrArg (fun z => z.testBit a) h
      simpa [Nat.testBit_and, Nat.testBit_or, testBit_one_pow] using this
    · have := congrArg (fun z => z.testBit b) h
      simpa [Nat.testBit_and, Nat.testBit_or, testBit_one_pow] using this
    · have := congrArg (fun z => z.testBit c) h
      simpa [Nat.testBit_and, Nat.testBit_or, testBit_one_pow] using this
  · rintro ⟨ha, hb, hc⟩
    apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_and, Nat.testBit_or, testBit_one_pow]
    by_cases hka : k = a
    · subst hka; simp [ha]
    · by_cases hkb : k = b
      · subst hkb; simp [hb]
      · by_cases hkc : k = c
        · subst hkc; simp [hc]
        · simp [hka, hkb, hkc]

private theorem anti7EdgeMasks_eq_pair :
    ∀ a b : Fin 7, anti7AdjB a.val b.val = true →
      ((1 <<< (min a.val b.val)) ||| (1 <<< (max a.val b.val))) ∈ anti7EdgeMasks := by decide

private theorem anti7EdgeMasks_mem_pair :
    ∀ e ∈ anti7EdgeMasks, ∃ a b : Fin 7,
      anti7AdjB a.val b.val = true ∧ e = ((1 <<< a.val) ||| (1 <<< b.val)) := by
  intro e he
  simp only [anti7EdgeMasks, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, 2, by decide, rfl⟩
  · exact ⟨0, 3, by decide, rfl⟩
  · exact ⟨0, 4, by decide, rfl⟩
  · exact ⟨0, 5, by decide, rfl⟩
  · exact ⟨1, 3, by decide, rfl⟩
  · exact ⟨1, 4, by decide, rfl⟩
  · exact ⟨1, 5, by decide, rfl⟩
  · exact ⟨1, 6, by decide, rfl⟩
  · exact ⟨2, 4, by decide, rfl⟩
  · exact ⟨2, 5, by decide, rfl⟩
  · exact ⟨2, 6, by decide, rfl⟩
  · exact ⟨3, 5, by decide, rfl⟩
  · exact ⟨3, 6, by decide, rfl⟩
  · exact ⟨4, 6, by decide, rfl⟩

theorem blocked7_spec {L P : Nat} (_hL : L < 128) :
    blocked7 L P = true ↔ ∃ i j : Fin 7,
      anti7AdjB i.val j.val = true ∧
      (((L >>> i.val) &&& 1) == 1) = true ∧ (((P >>> i.val) &&& 1) == 1) = true ∧
      (((L >>> j.val) &&& 1) == 1) = true ∧ (((P >>> j.val) &&& 1) == 1) = true := by
  unfold blocked7; dsimp only
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨e, he, hsub⟩
    obtain ⟨a, b, hab, rfl⟩ := anti7EdgeMasks_mem_pair e he
    obtain ⟨ha, hb⟩ := (and_pair_mask_iff (L &&& P) a.val b.val).mp hsub
    rw [Nat.testBit_and, Bool.and_eq_true] at ha hb
    refine ⟨a, b, hab, ?_, ?_, ?_, ?_⟩
    · rw [bit_eq_testBit]; exact ha.1
    · rw [bit_eq_testBit]; exact ha.2
    · rw [bit_eq_testBit]; exact hb.1
    · rw [bit_eq_testBit]; exact hb.2
  · rintro ⟨i, j, hab, hLi, hPi, hLj, hPj⟩
    rw [bit_eq_testBit] at hLi hPi hLj hPj
    refine ⟨(1 <<< min i.val j.val) ||| (1 <<< max i.val j.val), anti7EdgeMasks_eq_pair i j hab, ?_⟩
    refine (and_pair_mask_iff (L &&& P) _ _).mpr ?_
    by_cases hle : i.val ≤ j.val
    · rw [Nat.min_eq_left hle, Nat.max_eq_right hle, Nat.testBit_and, Nat.testBit_and, hLi, hPi, hLj, hPj]; simp
    · have hle' : j.val ≤ i.val := by omega
      rw [Nat.min_eq_right hle', Nat.max_eq_left hle', Nat.testBit_and, Nat.testBit_and, hLi, hPi, hLj, hPj]; simp

theorem blocked7_self_A : ∀ i : Fin 7, blocked7 (A7Mask i.val) (A7Mask i.val) = true := by decide
theorem blocked7_self_B : ∀ i : Fin 7, blocked7 (B7Mask i.val) (B7Mask i.val) = true := by decide
theorem A7Mask_bit : ∀ i j : Fin 7, (((A7Mask i.val >>> j.val) &&& 1) == 1) = anti7AdjB i.val j.val := by decide
theorem B7Mask_bit : ∀ i j : Fin 7, (((B7Mask i.val >>> j.val) &&& 1) == 1) =
    (j.val == i.val || j.val == (i.val + 1) % 7 || j.val == (i.val + 3) % 7 || j.val == (i.val + 4) % 7) := by decide

private theorem anti7_rot_B7 : ∀ r i j : Fin 7,
    (((B7Mask i.val >>> j.val) &&& 1) == 1) =
    (((B7Mask ((i.val + 7 - r.val) % 7) >>> ((j.val + 7 - r.val) % 7)) &&& 1) == 1) := by
  intro r i j
  rw [B7Mask_bit i j, B7Mask_bit ⟨(i.val + 7 - r.val) % 7, Nat.mod_lt _ (by omega)⟩ ⟨(j.val + 7 - r.val) % 7, Nat.mod_lt _ (by omega)⟩]
  dsimp only
  have h0 : ((j.val + 7 - r.val) % 7 == (i.val + 7 - r.val) % 7) = (j.val == i.val) := by
    by_cases h : j.val = i.val
    · rw [h]; simp
    · simp only [beq_false_of_ne h]
      exact beq_false_of_ne (by omega)
  have h1 : ((j.val + 7 - r.val) % 7 == ((i.val + 7 - r.val) % 7 + 1) % 7) = (j.val == (i.val + 1) % 7) := by
    by_cases h : j.val = (i.val + 1) % 7
    · rw [h, beq_self_eq_true]; exact beq_iff_eq.mpr (by omega)
    · rw [beq_false_of_ne h]; exact beq_false_of_ne (by omega)
  have h3 : ((j.val + 7 - r.val) % 7 == ((i.val + 7 - r.val) % 7 + 3) % 7) = (j.val == (i.val + 3) % 7) := by
    by_cases h : j.val = (i.val + 3) % 7
    · rw [h, beq_self_eq_true]; exact beq_iff_eq.mpr (by omega)
    · rw [beq_false_of_ne h]; exact beq_false_of_ne (by omega)
  have h4 : ((j.val + 7 - r.val) % 7 == ((i.val + 7 - r.val) % 7 + 4) % 7) = (j.val == (i.val + 4) % 7) := by
    by_cases h : j.val = (i.val + 4) % 7
    · rw [h, beq_self_eq_true]; exact beq_iff_eq.mpr (by omega)
    · rw [beq_false_of_ne h]; exact beq_false_of_ne (by omega)
  rw [h0, h1, h3, h4]

private theorem anti7TriMasks_mem :
    ∀ t ∈ anti7TriMasks, ∃ i : Fin 7,
      t = ((1 <<< i.val) ||| (1 <<< ((i.val + 2) % 7)) ||| (1 <<< ((i.val + 4) % 7))) := by
  intro t ht
  simp only [anti7TriMasks, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨4, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨6, by decide⟩

theorem isTF7_of_K4Free {n : Nat} (G : Rel n) (w : Fin n → Nat)
    (hK4 : ∀ a b c d, 0 < w a → 0 < w b → 0 < w c → 0 < w d →
      G a b → G a c → G a d → G b c → G b d → G c d → False)
    (f : Fin 7 → Fin n) (hfp : ∀ i, 0 < w (f i))
    (hfe : ∀ i j : Fin 7, anti7AdjB i.val j.val = true → G (f i) (f j))
    (v : Fin n) (hwv : 0 < w v) : isTF7 (trace7 G f v) = true := by
  unfold isTF7
  cases h : anti7TriMasks.any (fun t => (trace7 G f v &&& t) == t)
  · rfl
  · exfalso
    obtain ⟨t, ht, hsub⟩ := List.any_eq_true.mp h
    obtain ⟨i0, rfl⟩ := anti7TriMasks_mem t ht
    obtain ⟨hb0, hb2, hb4⟩ := (and_tri_mask_iff (trace7 G f v) _ _ _).mp hsub
    rw [← bit_eq_testBit] at hb0 hb2 hb4
    let i2 : Fin 7 := ⟨(i0.val + 2) % 7, Nat.mod_lt _ (by omega)⟩
    let i4 : Fin 7 := ⟨(i0.val + 4) % 7, Nat.mod_lt _ (by omega)⟩
    have hv0 : G v (f i0) := (adjB_iff G v _).mp ((trace7_bit G f v i0).symm.trans hb0)
    have hv2 : G v (f i2) := (adjB_iff G v _).mp ((trace7_bit G f v i2).symm.trans hb2)
    have hv4 : G v (f i4) := (adjB_iff G v _).mp ((trace7_bit G f v i4).symm.trans hb4)
    exact hK4 v (f i0) (f i2) (f i4) hwv (hfp i0) (hfp i2) (hfp i4)
      hv0 hv2 hv4 (hfe _ _ (anti7_c02 i0)) (hfe _ _ (anti7_c04 i0)) (hfe _ _ (anti7_c24 i0))

theorem anti7_excluded_rep {n : Nat} (G : Rel n) (hs : Simple G) (w : Fin n → Nat)
    (_hw : 0 < totalW w)
    (hK4 : ∀ a b c d, 0 < w a → 0 < w b → 0 < w c → 0 < w d →
      G a b → G a c → G a d → G b c → G b d → G c d → False)
    (hstrict : ∀ X Y : BSet n, Eligible G w X Y → 9 * sumW w X + 3 * sumW w Y < 4 * totalW w)
    (f : Fin 7 → Fin n) (hfp : ∀ i, 0 < w (f i))
    (hfe : ∀ i j : Fin 7, anti7AdjB i.val j.val = true → G (f i) (f j))
    (c : Anti7Cert) (hc : checkAnti7 c) (hidx : anti7CertIdxOk c = true)
    (hmask_eq : ∀ i : Fin 7,
      (∃ v : Fin n, 0 < w v ∧ trace7 G f v = B7Mask i.val) →
      ((c.mask >>> i.val) &&& 1) = 1)
    (hmask_wit : ∀ i : Fin 7,
      ((c.mask >>> i.val) &&& 1) = 1 →
      ∃ v : Fin n, 0 < w v ∧ trace7 G f v = B7Mask i.val) : False := by
  have ⟨hbud, hrows⟩ := hc
  simp only [checkAnti7Budget, Bool.and_eq_true, decide_eq_true_eq] at hbud
  have hs_pos : 0 < anti7Sval c := hbud.1
  have hs_le : 4 * anti7Sval c ≤ 3 * c.D := hbud.2
  simp only [anti7CertIdxOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hidx
  obtain ⟨⟨⟨⟨hi_miss, hi_pA⟩, hi_pB⟩, hi_zm⟩, hi_zp⟩ := hidx
  have hind := anti7_hom_induced G hs f
    (fun a b c' d => hK4 _ _ _ _ (hfp a) (hfp b) (hfp c') (hfp d)) hfe
  let L := trace7 G f
  let W := totalW w
  have htrace_fk : ∀ k : Fin 7, L (f k) = A7Mask k.val := fun k => by
    have hbit_eq : ∀ j : Fin 7, (((L (f k) >>> j.val) &&& 1) == 1) = (((A7Mask k.val >>> j.val) &&& 1) == 1) := by
      intro j
      rw [trace7_bit G f (f k) j, A7Mask_bit k j]
      cases ha : adjB G (f k) (f j)
      · have := (adjB_false_iff G _ _).mp ha
        cases hb : anti7AdjB k.val j.val; rfl; exact False.elim (this ((hind k j).mpr hb))
      · exact ((hind k j).mp ((adjB_iff G _ _).mp ha)).symm
    have hspec : ∀ x y : Nat, x < 128 → y < 128 →
        (∀ j : Fin 7, (((x >>> j.val) &&& 1) == 1) = (((y >>> j.val) &&& 1) == 1)) → x = y := by
      intro x y hx hy hb
      apply Nat.eq_of_testBit_eq; intro k
      by_cases hk : k < 7
      · have := hb ⟨k, hk⟩
        simpa [Nat.testBit, Nat.and_comm] using this
      · have h1 : x < 2 ^ k := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt hk))
        have h2 : y < 2 ^ k := Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt hk))
        rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
    exact hspec (L (f k)) (A7Mask k.val) (trace7_lt G f (f k)) (anti7_A_lt k) hbit_eq
  let active (i : Nat) : Bool := ((c.mask >>> i) &&& 1) == 1
  let zwit (i : Fin 7) : Fin n :=
    if h : ((c.mask >>> i.val) &&& 1) = 1 then Classical.choose (hmask_wit i h) else f 0
  have hzwit_spec : ∀ i : Fin 7, active i.val = true →
      0 < w (zwit i) ∧ L (zwit i) = B7Mask i.val := fun i ha => by
    have h1 : ((c.mask >>> i.val) &&& 1) = 1 := beq_iff_eq.mp ha
    simp only [zwit, h1, ↓reduceDIte]
    exact Classical.choose_spec (hmask_wit i h1)
  have hblk_false : ∀ (i : Fin 7) (v : Fin n), active i.val = true → 0 < w v →
      G (zwit i) v → blocked7 (L v) (B7Mask i.val) = false := by
    intro i v ha hwv hzv
    obtain ⟨hwz, hzL⟩ := hzwit_spec i ha
    cases hb : blocked7 (L v) (B7Mask i.val)
    · rfl
    · exfalso
      obtain ⟨a, b, hab, hva, hBa, hvb, hBb⟩ := (blocked7_spec (trace7_lt G f v)).mp hb
      have hza : G (zwit i) (f a) := (adjB_iff G _ _).mp ((trace7_bit G f _ a).symm.trans (by change ((L (zwit i) >>> a.val) &&& 1 == 1) = true; rw [hzL]; exact hBa))
      have hzb : G (zwit i) (f b) := (adjB_iff G _ _).mp ((trace7_bit G f _ b).symm.trans (by change ((L (zwit i) >>> b.val) &&& 1 == 1) = true; rw [hzL]; exact hBb))
      have hva' : G v (f a) := (adjB_iff G _ _).mp ((trace7_bit G f v a).symm.trans hva)
      have hvb' : G v (f b) := (adjB_iff G _ _).mp ((trace7_bit G f v b).symm.trans hvb)
      exact hK4 (zwit i) v (f a) (f b) hwz hwv (hfp a) (hfp b) hzv hza hzb hva' hvb' (hfe a b hab)
  let adjZ (i : Nat) (v : Fin n) : Bool :=
    if h : i < 7 then active i && adjB G (zwit ⟨i, h⟩) v else false
  -- Helper: bound for pair row (P with Y nonempty, P self-blocked)
  have hpair_bd : ∀ (P : Nat) (m : Nat) (y0 : Fin n),
      0 < w y0 → L y0 = P → blocked7 P P = true →
      (∀ x y : Fin n, 0 < w x → 0 < w y → blocked7 (L x) P = true → L y = P → ¬ G x y) →
      3 * ((List.finRange n).map (fun v => w v *
        ((if blocked7 (L v) P then 3 * m else 0) + (if L v == P then m else 0)))).sum ≤ 4 * m * W ∧
      (0 < m → 3 * ((List.finRange n).map (fun v => w v *
        ((if blocked7 (L v) P then 3 * m else 0) + (if L v == P then m else 0)))).sum < 4 * m * W) := by
    intro P m y0 hwy0 hLy0 hblkP hnoE
    let X : BSet n := fun v => decide (0 < w v) && blocked7 (L v) P
    let Y : BSet n := fun v => decide (0 < w v) && (L v == P)
    have hel : Eligible G w X Y := ⟨
      fun v hv => by simp [X] at hv; exact hv.1,
      fun v hv => by simp [Y] at hv; exact hv.1,
      ⟨y0, by simp [X, hwy0, hLy0, hblkP]⟩,
      ⟨y0, by simp [Y, hwy0, hLy0]⟩,
      fun x y hx hy => by
        simp [X] at hx; simp [Y] at hy
        exact hnoE x y hx.1 hy.1 hx.2 hy.2⟩
    have hst := hstrict X Y hel
    have heq : ((List.finRange n).map (fun v => w v *
        ((if blocked7 (L v) P then 3 * m else 0) + (if L v == P then m else 0)))).sum =
        m * (3 * sumW w X + sumW w Y) := by
      unfold sumW; rw [← lmul _ 3, ← ladd, ← lmul]
      refine lcong _ _ _ (fun v _ => ?_)
      by_cases hwv : 0 < w v
      · cases hb : blocked7 (L v) P <;> cases he : (L v == P) <;> simp [X, Y, hwv, hb, he]
        · rw [Nat.mul_comm (w v) m]
        · ac_rfl
        · rw [Nat.mul_add, Nat.mul_add]; ac_rfl
      · have h0 : w v = 0 := by omega
        simp [h0]
    rw [heq]
    constructor
    · have h1 := Nat.mul_le_mul_left m (Nat.le_of_lt hst)
      have h2 : 3 * (m * (3 * sumW w X + sumW w Y)) = m * (9 * sumW w X + 3 * sumW w Y) := by
        rw [Nat.mul_left_comm, Nat.mul_add]; congr 1; omega
      have h3 : 4 * m * W = m * (4 * W) := by rw [Nat.mul_assoc, Nat.mul_left_comm 4 m W]
      rw [h2, h3]; exact h1
    · intro hm
      have h1 := Nat.mul_lt_mul_of_pos_left hst hm
      have h2 : 3 * (m * (3 * sumW w X + sumW w Y)) = m * (9 * sumW w X + 3 * sumW w Y) := by
        rw [Nat.mul_left_comm, Nat.mul_add]; congr 1; omega
      have h3 : 4 * m * W = m * (4 * W) := by rw [Nat.mul_assoc, Nat.mul_left_comm 4 m W]
      rw [h2, h3]; exact h1
  -- Per-vertex weighted contribution inequalities:
  have hnoE_P : ∀ (P : Nat) (x y : Fin n),
      0 < w x → 0 < w y → blocked7 (L x) P = true → L y = P → ¬ G x y := by
    intro P x y hwx hwy hx hy hxy
    obtain ⟨a, b, hab, hxa, hPa, hxb, hPb⟩ := (blocked7_spec (trace7_lt G f x)).mp hx
    have h1 : G x (f a) := (adjB_iff G _ _).mp ((trace7_bit G f x a).symm.trans hxa)
    have h2 : G x (f b) := (adjB_iff G _ _).mp ((trace7_bit G f x b).symm.trans hxb)
    have h3 : G y (f a) := (adjB_iff G _ _).mp ((trace7_bit G f y a).symm.trans (by change ((L y >>> a.val) &&& 1 == 1) = true; rw [hy]; exact hPa))
    have h4 : G y (f b) := (adjB_iff G _ _).mp ((trace7_bit G f y b).symm.trans (by change ((L y >>> b.val) &&& 1 == 1) = true; rw [hy]; exact hPb))
    exact hK4 x y (f a) (f b) hwx hwy (hfp a) (hfp b) hxy h1 h2 h3 h4 (hfe a b hab)
  -- Define row-wise LHS and RHS sums in pure Nat (multiplied by 3 already on w-terms!)
  let rowSumL (g : Fin n → Nat) : Nat := ((List.finRange n).map (fun v => w v * g v)).sum
  -- Helper to sum strict row bounds generically
  have sum_strict : ∀ {α : Type} (xs : List α) (lhs : α → Nat) (wt : α → Nat),
      (∀ a ∈ xs, 3 * lhs a ≤ 4 * wt a * W ∧ (0 < wt a → 3 * lhs a < 4 * wt a * W)) →
      3 * (xs.map lhs).sum ≤ 4 * (xs.map wt).sum * W ∧
      (0 < (xs.map wt).sum → 3 * (xs.map lhs).sum < 4 * (xs.map wt).sum * W) := by
    intro α xs lhs wt hper
    induction xs with
    | nil => simp
    | cons a r ih =>
      simp only [List.map_cons, List.sum_cons, Nat.mul_add, Nat.add_mul]
      have ha := hper a List.mem_cons_self
      have hr := ih (fun x hx => hper x (List.mem_cons_of_mem _ hx))
      refine ⟨by omega, fun hpos => ?_⟩
      by_cases ha0 : 0 < wt a
      · have := ha.2 ha0; omega
      · have := hr.2 (by omega); omega
  -- Miss total
  have hmiss_tot : 3 * (c.miss.map (fun p => rowSumL (fun v => if ((L v >>> p.1) &&& 1) == 0 then 3 * p.2 else 0))).sum ≤
      4 * assocTotal c.miss * W ∧
      (0 < assocTotal c.miss → 3 * (c.miss.map (fun p => rowSumL (fun v => if ((L v >>> p.1) &&& 1) == 0 then 3 * p.2 else 0))).sum <
        4 * assocTotal c.miss * W) := by
    rw [assocTotal_eq_sum]
    refine sum_strict c.miss (fun p => rowSumL (fun v => if ((L v >>> p.1) &&& 1) == 0 then 3 * p.2 else 0)) (·.2) (fun p hp => ?_)
    have hp7 : p.1 < 7 := hi_miss p hp
    let X : BSet n := fun v => decide (0 < w v) && (((L v >>> p.1) &&& 1) == 0)
    let Y : BSet n := singletonB (f ⟨p.1, hp7⟩)
    have hel : Eligible G w X Y := ⟨
      fun v hv => by simp [X] at hv; exact hv.1,
      fun v hv => by simp [Y, singletonB] at hv; rw [hv]; exact hfp _,
      ⟨f ⟨p.1, hp7⟩, by
        simp only [X, Bool.and_eq_true, decide_eq_true_eq, mask_bit_zero_iff, Bool.not_eq_true']
        refine ⟨hfp _, ?_⟩
        change ((trace7 G f (f ⟨p.1, hp7⟩) >>> p.1) &&& 1 == 1) = false
        rw [trace7_bit G f (f ⟨p.1, hp7⟩) ⟨p.1, hp7⟩]
        exact (adjB_false_iff G _ _).mpr (hs.1 _)⟩,
      ⟨f ⟨p.1, hp7⟩, by simp [Y, singletonB]⟩,
      fun x y hx hy hxy => by
        simp [Y, singletonB] at hy; rw [hy] at hxy
        simp only [X, Bool.and_eq_true, mask_bit_zero_iff, Bool.not_eq_true'] at hx
        have hxf : ((trace7 G f x >>> p.1) &&& 1 == 1) = false := hx.2
        rw [trace7_bit G f x ⟨p.1, hp7⟩] at hxf
        exact ((adjB_false_iff G _ _).mp hxf) hxy⟩
    have hst := hstrict X Y hel
    have hYp : 0 < sumW w Y := sumW_pos_of_mem w (A := Y) (v := f ⟨p.1, hp7⟩) (by simp [Y, singletonB]) (hfp _)
    have h9X : 9 * sumW w X < 4 * W := by omega
    have heq : rowSumL (fun v => if ((L v >>> p.1) &&& 1) == 0 then 3 * p.2 else 0) = 3 * p.2 * sumW w X := by
      unfold rowSumL sumW; rw [← lmul]
      refine lcong _ _ _ (fun v _ => ?_)
      by_cases hwv : 0 < w v
      · dsimp only
        have hbit0 : (L v >>> p.1 &&& 1 == 0) = decide (L v >>> p.1 % 2 = 0) := by
          rw [Nat.and_one_is_mod]
          cases L v >>> p.1 % 2 with | zero => rfl | succ m => simp
        cases h0 : (((L v >>> p.1) &&& 1) == 0)
        · have hf : ¬ (L v >>> p.1 % 2 = 0) := by rw [hbit0] at h0; simpa using h0
          simp [X, hwv, hf]
        · have ht : L v >>> p.1 % 2 = 0 := by rw [hbit0] at h0; simpa using h0
          simp [X, hwv, ht]; rw [Nat.mul_comm (w v)]
      · have h0 : w v = 0 := by omega
        simp [h0]
    rw [heq]
    have hmul_eq : 3 * (3 * p.2 * sumW w X) = p.2 * (9 * sumW w X) := by
      calc 3 * (3 * p.2 * sumW w X) = 3 * (3 * (p.2 * sumW w X)) := by rw [Nat.mul_assoc]
        _ = 9 * (p.2 * sumW w X) := by rw [← Nat.mul_assoc]
        _ = p.2 * (9 * sumW w X) := by rw [Nat.mul_left_comm]
    have hrhs_eq : 4 * p.2 * W = p.2 * (4 * W) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm 4 p.2 W]
    rw [hmul_eq, hrhs_eq]
    exact ⟨Nat.mul_le_mul_left p.2 (Nat.le_of_lt h9X), fun hm => Nat.mul_lt_mul_of_pos_left h9X hm⟩
  have hpA_tot := sum_strict c.pairA
    (fun p => rowSumL (fun v => (if blocked7 (L v) (A7Mask p.1) then 3 * p.2 else 0) + (if L v == A7Mask p.1 then p.2 else 0)))
    (·.2) (fun p hp => by
      have hp7 := hi_pA p hp
      exact hpair_bd (A7Mask p.1) p.2 (f ⟨p.1, hp7⟩) (hfp _) (htrace_fk ⟨p.1, hp7⟩)
        (blocked7_self_A ⟨p.1, hp7⟩) (hnoE_P _))
  have hpB_tot := sum_strict c.pairB
    (fun p => rowSumL (fun v => (if blocked7 (L v) (B7Mask p.1) then 3 * p.2 else 0) + (if L v == B7Mask p.1 then p.2 else 0)))
    (·.2) (fun p hp => by
      have hspec := hi_pB p hp
      obtain ⟨hwz, hzL⟩ := hzwit_spec ⟨p.1, hspec.1⟩ (beq_iff_eq.mpr hspec.2)
      exact hpair_bd (B7Mask p.1) p.2 (zwit ⟨p.1, hspec.1⟩) hwz hzL
        (blocked7_self_B ⟨p.1, hspec.1⟩) (hnoE_P _))
  have hzm_tot := sum_strict c.zmiss
    (fun p => rowSumL (fun v => if adjZ p.1 v then 0 else 3 * p.2))
    (·.2) (fun p hp => by
      have hspec := hi_zm p hp
      have hact_b : active p.1 = true := beq_iff_eq.mpr hspec.2
      obtain ⟨hwz, _⟩ := hzwit_spec ⟨p.1, hspec.1⟩ hact_b
      let X : BSet n := fun v => decide (0 < w v) && !adjB G (zwit ⟨p.1, hspec.1⟩) v
      let Y : BSet n := singletonB (zwit ⟨p.1, hspec.1⟩)
      have hel : Eligible G w X Y := ⟨
        fun v hv => by simp [X] at hv; exact hv.1,
        fun v hv => by simp [Y, singletonB] at hv; rw [hv]; exact hwz,
        ⟨zwit ⟨p.1, hspec.1⟩, by simp [X, hwz, (adjB_false_iff G _ _).mpr (hs.1 _)]⟩,
        ⟨zwit ⟨p.1, hspec.1⟩, by simp [Y, singletonB]⟩,
        fun x y hx hy hxy => by
          simp [Y, singletonB] at hy; rw [hy] at hxy
          simp [X] at hx; exact ((adjB_false_iff G _ _).mp hx.2) (hs.2 _ _ hxy)⟩
      have hst := hstrict X Y hel
      have hYp : 0 < sumW w Y := sumW_pos_of_mem w (A := Y) (v := zwit ⟨p.1, hspec.1⟩) (by simp [Y, singletonB]) hwz
      have h9X : 9 * sumW w X < 4 * W := by omega
      have heq : rowSumL (fun v => if adjZ p.1 v then 0 else 3 * p.2) = 3 * p.2 * sumW w X := by
        unfold rowSumL sumW; rw [← lmul]
        refine lcong _ _ _ (fun v _ => ?_)
        by_cases hwv : 0 < w v
        · dsimp only
          have haz_eq : adjZ p.1 v = adjB G (zwit ⟨p.1, hspec.1⟩) v := by
            simp only [adjZ, hspec.1, ↓reduceDIte, hact_b, Bool.true_and]
          rw [haz_eq]
          cases ha : adjB G (zwit ⟨p.1, hspec.1⟩) v <;> simp [X, hwv, ha]
          rw [Nat.mul_comm (w v)]
        · have h0 : w v = 0 := by omega
          simp [h0]
      rw [heq]
      have hmul_eq : 3 * (3 * p.2 * sumW w X) = p.2 * (9 * sumW w X) := by
        calc 3 * (3 * p.2 * sumW w X) = 3 * (3 * (p.2 * sumW w X)) := by rw [Nat.mul_assoc]
          _ = 9 * (p.2 * sumW w X) := by rw [← Nat.mul_assoc]
          _ = p.2 * (9 * sumW w X) := by rw [Nat.mul_left_comm]
      have hrhs_eq : 4 * p.2 * W = p.2 * (4 * W) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm 4 p.2 W]
      rw [hmul_eq, hrhs_eq]
      exact ⟨Nat.mul_le_mul_left p.2 (Nat.le_of_lt h9X), fun hm => Nat.mul_lt_mul_of_pos_left h9X hm⟩)
  have hzp_tot := sum_strict c.zpair
    (fun t => rowSumL (fun v =>
      let ak := A7Mask t.2.1
      (if blocked7 (L v) ak then 3 * t.2.2 else 0) +
      (if adjZ t.1 v then
        (if !blocked7 (L v) ak && ((L v &&& ak &&& B7Mask t.1) != 0) then 3 * t.2.2 else 0) +
        (if L v == ak then t.2.2 else 0)
      else 0)))
    (·.2.2) (fun t ht => by
      obtain ⟨⟨⟨hi7, hk7⟩, hact⟩, hkB⟩ := hi_zp t ht
      have hact_b : active t.1 = true := beq_iff_eq.mpr hact
      obtain ⟨hwz, hzL⟩ := hzwit_spec ⟨t.1, hi7⟩ hact_b
      let ak := A7Mask t.2.1
      let hit (v : Fin n) : Bool := !blocked7 (L v) ak && ((L v &&& ak &&& B7Mask t.1) != 0)
      let X : BSet n := fun v => decide (0 < w v) && (blocked7 (L v) ak || (adjB G (zwit ⟨t.1, hi7⟩) v && hit v))
      let Y : BSet n := fun v => decide (0 < w v) && (adjB G (zwit ⟨t.1, hi7⟩) v && (L v == ak))
      have hzk : G (zwit ⟨t.1, hi7⟩) (f ⟨t.2.1, hk7⟩) :=
        (adjB_iff G _ _).mp ((trace7_bit G f _ ⟨t.2.1, hk7⟩).symm.trans (by
          change ((L (zwit ⟨t.1, hi7⟩) >>> t.2.1) &&& 1 == 1) = true
          rw [hzL]; exact beq_iff_eq.mpr hkB))
      have hLy0 : L (f ⟨t.2.1, hk7⟩) = ak := htrace_fk ⟨t.2.1, hk7⟩
      have hel : Eligible G w X Y := ⟨
        fun v hv => by simp [X] at hv; exact hv.1,
        fun v hv => by simp [Y] at hv; exact hv.1,
        ⟨f ⟨t.2.1, hk7⟩, by simp [X, hfp _, hLy0, ak, blocked7_self_A ⟨t.2.1, hk7⟩]⟩,
        ⟨f ⟨t.2.1, hk7⟩, by simp [Y, hfp _, hLy0, (adjB_iff G _ _).mpr hzk]⟩,
        fun x y hx hy hxy => by
          simp only [X, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hx
          simp only [Y, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hy
          rcases hx.2 with hblk | ⟨hzx, hhit⟩
          · exact hnoE_P ak x y hx.1 hy.1 hblk hy.2.2 hxy
          · simp only [hit, Bool.and_eq_true, bne_iff_ne] at hhit
            have hne0 : L x &&& ak &&& B7Mask t.1 ≠ 0 := hhit.2
            have hex_j : ∃ j : Fin 7, ((((L x &&& ak &&& B7Mask t.1) >>> j.val) &&& 1) == 1) = true := by
              apply Classical.byContradiction; intro hno
              refine hne0 (Nat.eq_of_testBit_eq (fun k => ?_))
              simp only [Nat.zero_testBit]
              by_cases hk : k < 7
              · cases hb : ((L x &&& ak &&& B7Mask t.1).testBit k)
                · rfl
                · exfalso; refine hno ⟨⟨k, hk⟩, ?_⟩
                  rw [bit_eq_testBit]; exact hb
              · have hlt : L x &&& ak &&& B7Mask t.1 < 2 ^ k := by
                  have h1 : L x &&& ak &&& B7Mask t.1 < 128 :=
                    Nat.lt_of_le_of_lt (Nat.and_le_left (n := L x &&& ak) (m := B7Mask t.1))
                      (Nat.lt_of_le_of_lt (Nat.and_le_left (n := L x) (m := ak)) (trace7_lt G f x))
                  exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt hk))
                exact Nat.testBit_lt_two_pow hlt
            obtain ⟨j, hj⟩ := hex_j
            have htb : ∀ u v k, ((((u &&& v) >>> k) &&& 1) == 1) =
                ((((u >>> k) &&& 1) == 1) && (((v >>> k) &&& 1) == 1)) := fun u v k => by
              rw [bit_eq_testBit, bit_eq_testBit, bit_eq_testBit, Nat.testBit_and]
            rw [htb, htb, Bool.and_eq_true, Bool.and_eq_true] at hj
            have hxj : G x (f j) := (adjB_iff G _ _).mp ((trace7_bit G f x j).symm.trans hj.1.1)
            have hyj : G y (f j) := (adjB_iff G _ _).mp ((trace7_bit G f y j).symm.trans (by change ((L y >>> j.val) &&& 1 == 1) = true; rw [hy.2.2]; exact hj.1.2))
            have hzj : G (zwit ⟨t.1, hi7⟩) (f j) := (adjB_iff G _ _).mp ((trace7_bit G f _ j).symm.trans (by change ((L (zwit ⟨t.1, hi7⟩) >>> j.val) &&& 1 == 1) = true; rw [hzL]; exact hj.2))
            exact hK4 x y (zwit ⟨t.1, hi7⟩) (f j) hx.1 hy.1 hwz (hfp j)
              hxy (hs.2 _ _ ((adjB_iff G _ _).mp hzx)) hxj (hs.2 _ _ ((adjB_iff G _ _).mp hy.2.1)) hyj hzj⟩
      have hst := hstrict X Y hel
      have heq : rowSumL (fun v =>
          (if blocked7 (L v) ak then 3 * t.2.2 else 0) +
          (if adjZ t.1 v then
            (if hit v then 3 * t.2.2 else 0) + (if L v == ak then t.2.2 else 0)
          else 0)) = t.2.2 * (3 * sumW w X + sumW w Y) := by
        unfold rowSumL sumW; rw [← lmul _ 3, ← ladd, ← lmul]
        refine lcong _ _ _ (fun v _ => ?_)
        by_cases hwv : 0 < w v
        · dsimp only
          have haz_eq : adjZ t.1 v = adjB G (zwit ⟨t.1, hi7⟩) v := by
            simp only [adjZ, hi7, ↓reduceDIte, hact_b, Bool.true_and]
          rw [haz_eq]
          cases hb : blocked7 (L v) ak <;> cases hzv : adjB G (zwit ⟨t.1, hi7⟩) v <;>
          cases hh : ((L v &&& ak &&& B7Mask t.1) != 0) <;> cases he : (L v == ak) <;>
          simp only [X, Y, hit, hwv, decide_true, Bool.true_and, hb, hzv, hh, he,
            Bool.false_eq_true, Bool.not_true, Bool.not_false, Bool.true_or, Bool.false_or,
            Bool.true_and, Bool.false_and, ↓reduceIte, Nat.add_zero, Nat.zero_add, Nat.mul_zero]
          all_goals first | rfl | (simp only [Nat.mul_add]; ac_rfl) | ac_rfl
        · have h0 : w v = 0 := by omega
          simp [h0]
      rw [heq]
      have h2 : 3 * (t.2.2 * (3 * sumW w X + sumW w Y)) = t.2.2 * (9 * sumW w X + 3 * sumW w Y) := by
        rw [Nat.mul_left_comm, Nat.mul_add]; congr 1; omega
      have h3 : 4 * t.2.2 * W = t.2.2 * (4 * W) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm 4 t.2.2 W]
      rw [h2, h3]
      exact ⟨Nat.mul_le_mul_left t.2.2 (Nat.le_of_lt hst), fun hm => Nat.mul_lt_mul_of_pos_left hst hm⟩)
  -- Move negative zmiss terms to RHS: 3 * (rowSumL (fun v => 3*p.2)) = 3 * rowSumL (if adjZ then 0 else 3*p.2) + 3 * rowSumL (if adjZ then 3*p.2 else 0)
  have hzm_split : (c.zmiss.map (fun p => rowSumL (fun _ => 3 * p.2))).sum =
      (c.zmiss.map (fun p => rowSumL (fun v => if adjZ p.1 v then 0 else 3 * p.2))).sum +
      (c.zmiss.map (fun p => rowSumL (fun v => if adjZ p.1 v then 3 * p.2 else 0))).sum := by
    rw [← ladd]
    refine lcong _ _ _ (fun p _ => ?_)
    unfold rowSumL; rw [← ladd]
    refine lcong _ _ _ (fun v _ => by dsimp only; cases adjZ p.1 v <;> simp)
  -- Combine all strict rows: 3 * LHS_mainPos + 3 * LHS_auxPos < 4 * sval * W + 3 * RHS_mainNeg + 3 * RHS_auxNeg
  -- First prove pointwise: for every v with 0 < w v,
  --   anti7MainNeg c (L v) + c.D ≤ anti7MainPos c (L v)
  --   and for each i < 7, if adjZ i v = true, anti7AuxNeg c i ≤ anti7AuxPos c i (L v)
  have hL_allowed : ∀ v : Fin n, 0 < w v → allowed7 c.mask (L v) = true := by
    intro v hwv
    have hspec := anti7_b7Idx_spec (L v) (trace7_lt G f v)
    unfold allowed7
    cases hb : b7Idx (L v) with
    | none => rfl
    | some idx =>
      rw [hb] at hspec
      exact beq_iff_eq.mpr (hmask_eq ⟨idx, hspec.1⟩ ⟨v, hwv, hspec.2.symm⟩)
  have hpt_main : ∀ v : Fin n, 0 < w v → anti7MainNeg c (L v) + c.D ≤ anti7MainPos c (L v) := by
    intro v hwv
    have hrow := hrows (L v) (isTF7_of_K4Free G w hK4 f hfp hfe v hwv) (trace7_lt G f v)
    simp only [checkAnti7Row, Bool.and_eq_true] at hrow
    have hm := hrow.1.1.1.1.1.1.1
    simp only [checkMainL, hL_allowed v hwv, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hm
    exact hm
  have hpt_aux : ∀ (i : Nat) (v : Fin n), 0 < w v → adjZ i v = true →
      anti7AuxNeg c i ≤ anti7AuxPos c i (L v) := by
    intro i v hwv haz
    have hi7 : i < 7 := by by_cases h : i < 7; exact h; simp [adjZ, h] at haz
    simp only [adjZ, hi7, ↓reduceDIte, Bool.and_eq_true] at haz
    have hnb := hblk_false ⟨i, hi7⟩ v haz.1 hwv ((adjB_iff G _ _).mp haz.2)
    have hrow := hrows (L v) (isTF7_of_K4Free G w hK4 f hfp hfe v hwv) (trace7_lt G f v)
    simp only [checkAnti7Row, Bool.and_eq_true] at hrow
    have hbit : ((c.mask >>> i) &&& 1) == 1 := haz.1
    have hch : checkAuxIL c i (L v) = true := by
      have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
      rcases hi_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have h' := hrow.1.1.1.1.1.1.2; rw [hbit] at h'; simpa using h'
      · have h' := hrow.1.1.1.1.1.2; rw [hbit] at h'; simpa using h'
      · have h' := hrow.1.1.1.1.2; rw [hbit] at h'; simpa using h'
      · have h' := hrow.1.1.1.2; rw [hbit] at h'; simpa using h'
      · have h' := hrow.1.1.2; rw [hbit] at h'; simpa using h'
      · have h' := hrow.1.2; rw [hbit] at h'; simpa using h'
      · have h' := hrow.2; rw [hbit] at h'; simpa using h'
    simp only [checkAuxIL, hL_allowed v hwv, Bool.not_true, Bool.false_or, hnb, decide_eq_true_eq] at hch
    exact hch
  -- Express sum over rows = rowSumL of anti7MainPos / anti7AuxPos / anti7MainNeg / anti7AuxNeg!
  have hsum_mainPos :
      (c.miss.map (fun p => rowSumL (fun v => if ((L v >>> p.1) &&& 1) == 0 then 3 * p.2 else 0))).sum +
      (c.pairA.map (fun p => rowSumL (fun v => (if blocked7 (L v) (A7Mask p.1) then 3 * p.2 else 0) + (if L v == A7Mask p.1 then p.2 else 0)))).sum +
      (c.pairB.map (fun p => rowSumL (fun v => (if blocked7 (L v) (B7Mask p.1) then 3 * p.2 else 0) + (if L v == B7Mask p.1 then p.2 else 0)))).sum +
      (c.zmiss.map (fun p => rowSumL (fun _ => 3 * p.2))).sum +
      (c.zpair.map (fun t => rowSumL (fun v => if blocked7 (L v) (A7Mask t.2.1) then 3 * t.2.2 else 0))).sum =
      rowSumL (fun v => anti7MainPos c (L v)) := by
    have hsw : ∀ {α : Type} (xs : List α) (g : α → Fin n → Nat),
        (xs.map (fun a => rowSumL (g a))).sum = rowSumL (fun v => sumList (xs.map (fun a => g a v))) := by
      intro α xs g; unfold rowSumL
      rw [ldc]
      refine lcong _ _ _ (fun v _ => by dsimp only; rw [sumList_eq_sum, ← lmul])
    rw [hsw, hsw, hsw, hsw, hsw]
    unfold rowSumL; rw [← ladd, ← ladd, ← ladd, ← ladd]
    refine lcong _ _ _ (fun v _ => by
      simp only [anti7MainPos]; rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add])
  have hsum_auxPos :
      (c.zpair.map (fun t => rowSumL (fun v => if adjZ t.1 v then
        (if !blocked7 (L v) (A7Mask t.2.1) && ((L v &&& A7Mask t.2.1 &&& B7Mask t.1) != 0) then 3 * t.2.2 else 0) +
        (if L v == A7Mask t.2.1 then t.2.2 else 0) else 0))).sum +
      ((List.range 7).map (fun i => rowSumL (fun v => if adjZ i v then assocSum (c.auxOf i) (L v) else 0))).sum =
      rowSumL (fun v => ((List.range 7).map (fun i => if adjZ i v then anti7AuxPos c i (L v) else 0)).sum) := by
    have h1 : (c.zpair.map (fun t => rowSumL (fun v => if adjZ t.1 v then
        (if !blocked7 (L v) (A7Mask t.2.1) && ((L v &&& A7Mask t.2.1 &&& B7Mask t.1) != 0) then 3 * t.2.2 else 0) +
        (if L v == A7Mask t.2.1 then t.2.2 else 0) else 0))).sum =
      rowSumL (fun v => ((List.range 7).map (fun i => if adjZ i v then
        sumList (c.zpair.map (fun t => if t.1 == i then
          (if !blocked7 (L v) (A7Mask t.2.1) && ((L v &&& A7Mask t.2.1 &&& B7Mask i) != 0) then 3 * t.2.2 else 0) +
          (if L v == A7Mask t.2.1 then t.2.2 else 0) else 0)) else 0)).sum) := by
      unfold rowSumL; rw [ldc]
      refine lcong _ _ _ (fun v _ => by
        dsimp only; rw [lmul]; congr 1
        have aux : ∀ xs : List (Nat × Nat × Nat), (∀ t ∈ xs, t.1 < 7) →
            (xs.map (fun t => if adjZ t.1 v then
              (if !blocked7 (L v) (A7Mask t.2.1) && ((L v &&& A7Mask t.2.1 &&& B7Mask t.1) != 0) then 3 * t.2.2 else 0) +
              (if L v == A7Mask t.2.1 then t.2.2 else 0) else 0)).sum =
            ((List.range 7).map (fun i => if adjZ i v then
              sumList (xs.map (fun t => if t.1 == i then
                (if !blocked7 (L v) (A7Mask t.2.1) && ((L v &&& A7Mask t.2.1 &&& B7Mask i) != 0) then 3 * t.2.2 else 0) +
                (if L v == A7Mask t.2.1 then t.2.2 else 0) else 0)) else 0)).sum := by
          intro xs hxs
          have hrhs : ((List.range 7).map (fun i => if adjZ i v then
              sumList (xs.map (fun t => if t.1 == i then
                (if !blocked7 (L v) (A7Mask t.2.1) && ((L v &&& A7Mask t.2.1 &&& B7Mask i) != 0) then 3 * t.2.2 else 0) +
                (if L v == A7Mask t.2.1 then t.2.2 else 0) else 0)) else 0)).sum =
            (xs.map (fun t => ((List.range 7).map (fun i => if adjZ i v && (t.1 == i) then
                (if !blocked7 (L v) (A7Mask t.2.1) && ((L v &&& A7Mask t.2.1 &&& B7Mask i) != 0) then 3 * t.2.2 else 0) +
                (if L v == A7Mask t.2.1 then t.2.2 else 0) else 0)).sum)).sum := by
            rw [ldc]
            refine lcong _ _ _ (fun i _ => ?_)
            cases adjZ i v
            · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact (lzero _).symm
            · simp only [Bool.true_and, ↓reduceIte, sumList_eq_sum]
          rw [hrhs]
          refine lcong _ _ _ (fun t ht => ?_)
          have ht7 := hxs t ht
          have hsingle : ∀ l : List Nat, l.Nodup → t.1 ∈ l →
              (l.map (fun i => if adjZ i v && (t.1 == i) then
                (if !blocked7 (L v) (A7Mask t.2.1) && ((L v &&& A7Mask t.2.1 &&& B7Mask i) != 0) then 3 * t.2.2 else 0) +
                (if L v == A7Mask t.2.1 then t.2.2 else 0) else 0)).sum =
              (if adjZ t.1 v then
                (if !blocked7 (L v) (A7Mask t.2.1) && ((L v &&& A7Mask t.2.1 &&& B7Mask t.1) != 0) then 3 * t.2.2 else 0) +
                (if L v == A7Mask t.2.1 then t.2.2 else 0) else 0) := by
            intro l hnd hm; induction l with
            | nil => cases hm
            | cons a r ihr =>
              rw [List.nodup_cons] at hnd; simp only [List.map_cons, List.sum_cons]
              by_cases ha : a = t.1
              · rw [ha]
                have hr0 : (r.map (fun i => if adjZ i v && (t.1 == i) then
                    (if !blocked7 (L v) (A7Mask t.2.1) && ((L v &&& A7Mask t.2.1 &&& B7Mask i) != 0) then 3 * t.2.2 else 0) +
                    (if L v == A7Mask t.2.1 then t.2.2 else 0) else 0)).sum = 0 :=
                  (lcong r _ (fun _ => 0) (fun i hi => by
                    have hne : t.1 ≠ i := fun e => hnd.1 (ha ▸ e ▸ hi)
                    simp [beq_false_of_ne hne])).trans (lzero r)
                simp only [beq_self_eq_true, Bool.and_true, hr0, Nat.add_zero]
              · have hne : t.1 ≠ a := fun e => ha e.symm
                have hm' := (List.mem_cons.mp hm).resolve_left hne
                rw [beq_false_of_ne hne]; simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
                exact ihr hnd.2 hm'
          exact (hsingle (List.range 7) List.nodup_range (List.mem_range.mpr ht7)).symm
        exact aux c.zpair (fun t ht => (hi_zp t ht).1.1.1))
    have h2 : ((List.range 7).map (fun i => rowSumL (fun v => if adjZ i v then assocSum (c.auxOf i) (L v) else 0))).sum =
        rowSumL (fun v => ((List.range 7).map (fun i => if adjZ i v then assocSum (c.auxOf i) (L v) else 0)).sum) := by
      unfold rowSumL; rw [ldc]
      refine lcong _ _ _ (fun v _ => lmul _ _ _)
    rw [h1, h2]
    unfold rowSumL; rw [← ladd]
    refine lcong _ _ _ (fun v _ => by
      dsimp only; rw [← Nat.mul_add]; congr 1
      rw [← ladd]
      refine lcong _ _ _ (fun i _ => by cases adjZ i v <;> simp [anti7AuxPos]; omega))
  have haux_le_mainNeg :
      ((List.range 7).map (fun i => rowSumL (fun v => if adjZ i v then assocSum (c.auxOf i) (L v) else 0))).sum ≤
      rowSumL (fun v => anti7MainNeg c (L v)) := by
    unfold rowSumL; rw [ldc]
    refine list_sum_map_le' _ _ _ (fun v _ => by
      dsimp only; rw [lmul]
      refine Nat.mul_le_mul_left (w v) ?_
      change ((List.range 7).map (fun i => if adjZ i v then assocSum (c.auxOf i) (L v) else 0)).sum ≤ _
      have hr : List.range 7 = [0, 1, 2, 3, 4, 5, 6] := rfl
      rw [hr]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
        Anti7Cert.auxOf, anti7MainNeg]
      have hle : ∀ (b : Bool) (x : Nat), (if b then x else 0) ≤ x := fun b x => by cases b <;> simp
      have := hle (adjZ 0 v) (assocSum c.aux0 (L v))
      have := hle (adjZ 1 v) (assocSum c.aux1 (L v))
      have := hle (adjZ 2 v) (assocSum c.aux2 (L v))
      have := hle (adjZ 3 v) (assocSum c.aux3 (L v))
      have := hle (adjZ 4 v) (assocSum c.aux4 (L v))
      have := hle (adjZ 5 v) (assocSum c.aux5 (L v))
      have := hle (adjZ 6 v) (assocSum c.aux6 (L v))
      omega)
  have hsum_auxNeg :
      (c.zmiss.map (fun p => rowSumL (fun v => if adjZ p.1 v then 3 * p.2 else 0))).sum =
      rowSumL (fun v => ((List.range 7).map (fun i => if adjZ i v then anti7AuxNeg c i else 0)).sum) := by
    unfold rowSumL; rw [ldc]
    refine lcong _ _ _ (fun v _ => by
      dsimp only; rw [lmul]; congr 1
      have hrhs : ((List.range 7).map (fun i => if adjZ i v then anti7AuxNeg c i else 0)).sum =
          (c.zmiss.map (fun p => ((List.range 7).map (fun i => if adjZ i v && (p.1 == i) then 3 * p.2 else 0)).sum)).sum := by
        rw [← ldc]
        refine lcong _ _ _ (fun i _ => ?_)
        cases adjZ i v
        · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact (lzero _).symm
        · simp only [Bool.true_and, ↓reduceIte, anti7AuxNeg, assocSum_eq_sum]
          rw [Nat.mul_comm _ 3, ← lmul]
          exact lcong _ _ _ (fun p _ => by cases (p.1 == i) <;> simp)
      refine Eq.trans ?_ hrhs.symm
      refine lcong _ _ _ (fun p hp => ?_)
      have hp7 := (hi_zm p hp).1
      have hsingle : ∀ l : List Nat, l.Nodup → p.1 ∈ l →
          (l.map (fun i => if adjZ i v && (p.1 == i) then 3 * p.2 else 0)).sum =
          (if adjZ p.1 v then 3 * p.2 else 0) := by
        intro l hnd hm; induction l with
        | nil => cases hm
        | cons a r ihr =>
          rw [List.nodup_cons] at hnd; simp only [List.map_cons, List.sum_cons]
          by_cases ha : a = p.1
          · rw [ha]
            have hr0 : (r.map (fun i => if adjZ i v && (p.1 == i) then 3 * p.2 else 0)).sum = 0 :=
              (lcong r _ (fun _ => 0) (fun i hi => by
                have hne : p.1 ≠ i := fun e => hnd.1 (ha ▸ e ▸ hi)
                simp [beq_false_of_ne hne])).trans (lzero r)
            simp only [beq_self_eq_true, Bool.and_true, hr0, Nat.add_zero]
          · have hne : p.1 ≠ a := fun e => ha e.symm
            rw [beq_false_of_ne hne]; simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
            exact ihr hnd.2 ((List.mem_cons.mp hm).resolve_left hne)
      exact (hsingle (List.range 7) List.nodup_range (List.mem_range.mpr hp7)).symm)
  -- Lower bound from pointwise coverage:
  have hcov_main : rowSumL (fun v => anti7MainNeg c (L v)) + c.D * W ≤ rowSumL (fun v => anti7MainPos c (L v)) := by
    unfold rowSumL W totalW
    rw [← lmul, ← ladd]
    refine list_sum_map_le' _ _ _ (fun v _ => by
      by_cases hwv : 0 < w v
      · have hp := hpt_main v hwv
        rw [Nat.mul_comm c.D (w v), ← Nat.mul_add]
        exact Nat.mul_le_mul_left (w v) hp
      · have h0 : w v = 0 := by omega
        simp [h0])
  have hcov_aux : rowSumL (fun v => ((List.range 7).map (fun i => if adjZ i v then anti7AuxNeg c i else 0)).sum) ≤
      rowSumL (fun v => ((List.range 7).map (fun i => if adjZ i v then anti7AuxPos c i (L v) else 0)).sum) := by
    unfold rowSumL
    refine list_sum_map_le' _ _ _ (fun v _ => by
      by_cases hwv : 0 < w v
      · refine Nat.mul_le_mul_left (w v) (list_sum_map_le' _ _ _ (fun i _ => ?_))
        cases haz : adjZ i v
        · simp
        · simp [hpt_aux i v hwv haz]
      · have h0 : w v = 0 := by omega
        simp [h0])
  -- Upper bound from summing all strict rows!
  have hsval_eq : anti7Sval c =
      assocTotal c.miss + (c.pairA.map (·.2)).sum + (c.pairB.map (·.2)).sum +
      (c.zmiss.map (·.2)).sum + (c.zpair.map (·.2.2)).sum := by
    unfold anti7Sval; rw [assocTotal_eq_sum c.pairA, assocTotal_eq_sum c.pairB, assocTotal_eq_sum c.zmiss, sumList_eq_sum]
  have hzp_split : (c.zpair.map (fun t => rowSumL (fun v =>
      (if blocked7 (L v) (A7Mask t.2.1) then 3 * t.2.2 else 0) +
      (if adjZ t.1 v then
        (if !blocked7 (L v) (A7Mask t.2.1) && ((L v &&& A7Mask t.2.1 &&& B7Mask t.1) != 0) then 3 * t.2.2 else 0) +
        (if L v == A7Mask t.2.1 then t.2.2 else 0)
      else 0)))).sum =
    (c.zpair.map (fun t => rowSumL (fun v => if blocked7 (L v) (A7Mask t.2.1) then 3 * t.2.2 else 0))).sum +
    (c.zpair.map (fun t => rowSumL (fun v => if adjZ t.1 v then
        (if !blocked7 (L v) (A7Mask t.2.1) && ((L v &&& A7Mask t.2.1 &&& B7Mask t.1) != 0) then 3 * t.2.2 else 0) +
        (if L v == A7Mask t.2.1 then t.2.2 else 0) else 0))).sum := by
    rw [← ladd]; refine lcong _ _ _ (fun t _ => by unfold rowSumL; rw [← ladd]; refine lcong _ _ _ (fun v _ => by rw [Nat.mul_add]))
  have hstrict_sum :
      3 * (rowSumL (fun v => anti7MainPos c (L v)) +
           (c.zpair.map (fun t => rowSumL (fun v => if adjZ t.1 v then
             (if !blocked7 (L v) (A7Mask t.2.1) && ((L v &&& A7Mask t.2.1 &&& B7Mask t.1) != 0) then 3 * t.2.2 else 0) +
             (if L v == A7Mask t.2.1 then t.2.2 else 0) else 0))).sum) <
      4 * anti7Sval c * W +
      3 * (c.zmiss.map (fun p => rowSumL (fun v => if adjZ p.1 v then 3 * p.2 else 0))).sum := by
    let sm := (c.miss.map (fun p => rowSumL (fun v => if ((L v >>> p.1) &&& 1) == 0 then 3 * p.2 else 0))).sum
    let spA := (c.pairA.map (fun p => rowSumL (fun v => (if blocked7 (L v) (A7Mask p.1) then 3 * p.2 else 0) + (if L v == A7Mask p.1 then p.2 else 0)))).sum
    let spB := (c.pairB.map (fun p => rowSumL (fun v => (if blocked7 (L v) (B7Mask p.1) then 3 * p.2 else 0) + (if L v == B7Mask p.1 then p.2 else 0)))).sum
    let szm0 := (c.zmiss.map (fun p => rowSumL (fun v => if adjZ p.1 v then 0 else 3 * p.2))).sum
    let szm1 := (c.zmiss.map (fun p => rowSumL (fun v => if adjZ p.1 v then 3 * p.2 else 0))).sum
    let szp0 := (c.zpair.map (fun t => rowSumL (fun v => if blocked7 (L v) (A7Mask t.2.1) then 3 * t.2.2 else 0))).sum
    let szp1 := (c.zpair.map (fun t => rowSumL (fun v => if adjZ t.1 v then
      (if !blocked7 (L v) (A7Mask t.2.1) && ((L v &&& A7Mask t.2.1 &&& B7Mask t.1) != 0) then 3 * t.2.2 else 0) +
      (if L v == A7Mask t.2.1 then t.2.2 else 0) else 0))).sum
    have hL_rw : rowSumL (fun v => anti7MainPos c (L v)) + szp1 =
        (sm + spA + spB + szm0 + (szp0 + szp1)) + szm1 := by
      have h1 := hsum_mainPos.symm
      change rowSumL (fun v => anti7MainPos c (L v)) =
        sm + spA + spB + (c.zmiss.map (fun p => rowSumL (fun _ => 3 * p.2))).sum + szp0 at h1
      have h2 : (c.zmiss.map (fun p => rowSumL (fun _ => 3 * p.2))).sum = szm0 + szm1 := hzm_split
      rw [h1, h2]
      calc sm + spA + spB + (szm0 + szm1) + szp0 + szp1
          = (sm + spA + spB + szm0 + szm1) + (szp0 + szp1) := by
            rw [Nat.add_assoc (sm + spA + spB + (szm0 + szm1)), ← Nat.add_assoc (sm + spA + spB) szm0 szm1]
        _ = (sm + spA + spB + szm0 + (szp0 + szp1)) + szm1 := by rw [Nat.add_right_comm _ szm1]
    change 3 * (rowSumL (fun v => anti7MainPos c (L v)) + szp1) < 4 * anti7Sval c * W + 3 * szm1
    rw [hL_rw, Nat.mul_add]
    refine Nat.add_lt_add_right ?_ (3 * szm1)
    have h1 : 3 * sm ≤ 4 * assocTotal c.miss * W := hmiss_tot.1
    have h2 : 3 * spA ≤ 4 * (c.pairA.map (·.2)).sum * W := hpA_tot.1
    have h3 : 3 * spB ≤ 4 * (c.pairB.map (·.2)).sum * W := hpB_tot.1
    have h4 : 3 * szm0 ≤ 4 * (c.zmiss.map (·.2)).sum * W := hzm_tot.1
    have h5 : 3 * (szp0 + szp1) ≤ 4 * (c.zpair.map (·.2.2)).sum * W := by rw [← hzp_split]; exact hzp_tot.1
    have hadd_rhs : 4 * anti7Sval c * W =
        4 * assocTotal c.miss * W + 4 * (c.pairA.map (·.2)).sum * W +
        4 * (c.pairB.map (·.2)).sum * W + 4 * (c.zmiss.map (·.2)).sum * W +
        4 * (c.zpair.map (·.2.2)).sum * W := by
      rw [hsval_eq]; simp only [Nat.mul_add, Nat.add_mul]
    rw [hadd_rhs]
    have hmul_lhs : 3 * (sm + spA + spB + szm0 + (szp0 + szp1)) =
        3 * sm + 3 * spA + 3 * spB + 3 * szm0 + 3 * (szp0 + szp1) := by
      simp only [Nat.mul_add]
    rw [hmul_lhs]
    have hsum_strict : ∀ a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 : Nat,
        a1 ≤ b1 → a2 ≤ b2 → a3 ≤ b3 → a4 ≤ b4 → a5 ≤ b5 →
        (a1 < b1 ∨ a2 < b2 ∨ a3 < b3 ∨ a4 < b4 ∨ a5 < b5) →
        a1 + a2 + a3 + a4 + a5 < b1 + b2 + b3 + b4 + b5 := by
      intro a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 l1 l2 l3 l4 l5 hs'
      omega
    have hpos_any : 0 < assocTotal c.miss ∨ 0 < (c.pairA.map (·.2)).sum ∨
        0 < (c.pairB.map (·.2)).sum ∨ 0 < (c.zmiss.map (·.2)).sum ∨ 0 < (c.zpair.map (·.2.2)).sum := by
      have : 0 < assocTotal c.miss + (c.pairA.map (·.2)).sum + (c.pairB.map (·.2)).sum +
          (c.zmiss.map (·.2)).sum + (c.zpair.map (·.2.2)).sum := hsval_eq ▸ hs_pos
      generalize assocTotal c.miss = a1, (c.pairA.map (·.2)).sum = a2,
        (c.pairB.map (·.2)).sum = a3, (c.zmiss.map (·.2)).sum = a4, (c.zpair.map (·.2.2)).sum = a5 at this ⊢
      omega
    refine hsum_strict _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 ?_
    rcases hpos_any with h | h | h | h | h
    · exact .inl (hmiss_tot.2 h)
    · exact .inr (.inl (hpA_tot.2 h))
    · exact .inr (.inr (.inl (hpB_tot.2 h)))
    · exact .inr (.inr (.inr (.inl (hzm_tot.2 h))))
    · exact .inr (.inr (.inr (.inr (by rw [show szp0 + szp1 = _ from hzp_split.symm]; exact hzp_tot.2 h))))
  have hbudget_W : 4 * anti7Sval c * W ≤ 3 * (c.D * W) := by
    rw [← Nat.mul_assoc 3 c.D W]
    exact Nat.mul_le_mul_right W hs_le
  have hfinal_lo : rowSumL (fun v => anti7MainNeg c (L v)) + c.D * W +
      rowSumL (fun v => ((List.range 7).map (fun i => if adjZ i v then anti7AuxNeg c i else 0)).sum) ≤
      rowSumL (fun v => anti7MainPos c (L v)) +
      (c.zpair.map (fun t => rowSumL (fun v => if adjZ t.1 v then
        (if !blocked7 (L v) (A7Mask t.2.1) && ((L v &&& A7Mask t.2.1 &&& B7Mask t.1) != 0) then 3 * t.2.2 else 0) +
        (if L v == A7Mask t.2.1 then t.2.2 else 0) else 0))).sum +
      ((List.range 7).map (fun i => rowSumL (fun v => if adjZ i v then assocSum (c.auxOf i) (L v) else 0))).sum := by
    have := Nat.add_le_add hcov_main hcov_aux
    rwa [← hsum_auxPos, ← Nat.add_assoc] at this
  have hfinal_eq : c.D * W +
      (c.zmiss.map (fun p => rowSumL (fun v => if adjZ p.1 v then 3 * p.2 else 0))).sum ≤
      rowSumL (fun v => anti7MainPos c (L v)) +
      (c.zpair.map (fun t => rowSumL (fun v => if adjZ t.1 v then
        (if !blocked7 (L v) (A7Mask t.2.1) && ((L v &&& A7Mask t.2.1 &&& B7Mask t.1) != 0) then 3 * t.2.2 else 0) +
        (if L v == A7Mask t.2.1 then t.2.2 else 0) else 0))).sum := by
    rw [hsum_auxNeg]
    have hstep_gen : ∀ A B C D E : Nat, E ≤ A → A + B + C ≤ D + E → B + C ≤ D := by
      intro A B C D E h1 h2; omega
    exact hstep_gen _ _ _ _ _ haux_le_mainNeg hfinal_lo
  have h3_lo := Nat.mul_le_mul_left 3 hfinal_eq
  rw [Nat.mul_add] at h3_lo
  have hcontra := Nat.lt_of_le_of_lt h3_lo hstrict_sum
  have hbud2 := Nat.add_le_add_right hbudget_W (3 * (c.zmiss.map (fun p => rowSumL (fun v => if adjZ p.1 v then 3 * p.2 else 0))).sum)
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hcontra hbud2)

/-- Main Section 2.1 exclusion theorem: no edge-preserving map from anti-C7
    exists in a simple weighted K4-free graph with `9*|X| + 3*|Y| < 4*|V|`. -/
theorem anti7_excluded {n : Nat} (G : Rel n) (hs : Simple G) (w : Fin n → Nat)
    (hw : 0 < totalW w)
    (hK4 : ∀ a b c d, 0 < w a → 0 < w b → 0 < w c → 0 < w d →
      G a b → G a c → G a d → G b c → G b d → G c d → False)
    (hstrict : ∀ X Y : BSet n, Eligible G w X Y → 9 * sumW w X + 3 * sumW w Y < 4 * totalW w)
    (f : Fin 7 → Fin n) (hfp : ∀ i, 0 < w (f i))
    (hfe : ∀ i j : Fin 7, anti7AdjB i.val j.val = true → G (f i) (f j)) : False := by
  let occ (i : Fin 7) : Bool := by
    classical exact decide (∃ v : Fin n, 0 < w v ∧ trace7 G f v = B7Mask i.val)
  let rawMask : Nat := (List.range 7).foldl (fun acc i =>
    if h : i < 7 then (if occ ⟨i, h⟩ then acc ||| (1 <<< i) else acc) else acc) 0
  have hraw_lt : rawMask < 128 := by
    let bs : Nat → Bool := fun j => if h : j < 7 then occ ⟨j, h⟩ else false
    have h1 : rawMask = (List.range 7).foldl (fun acc j => if bs j then acc ||| (1 <<< j) else acc) 0 := by
      unfold rawMask
      have aux : ∀ (xs : List Nat) (init : Nat),
          xs.foldl (fun acc j => if h : j < 7 then (if occ ⟨j, h⟩ then acc ||| (1 <<< j) else acc) else acc) init =
          xs.foldl (fun acc j => if bs j then acc ||| (1 <<< j) else acc) init := by
        intro xs; induction xs with
        | nil => intro _; rfl
        | cons a r ih =>
          intro init; simp only [List.foldl_cons]
          have he : (if h : a < 7 then (if occ ⟨a, h⟩ then init ||| (1 <<< a) else init) else init) =
              (if bs a then init ||| (1 <<< a) else init) := by by_cases ha : a < 7 <;> simp [bs, ha]
          rw [he]; exact ih _
      exact aux (List.range 7) 0
    rw [h1]; exact fold_or_lt_pow bs 7 (List.range 7) 0 (fun i hi => List.mem_range.mp hi) (by decide)
  have hraw_bit : ∀ i : Fin 7, (((rawMask >>> i.val) &&& 1) == 1) = occ i := by
    intro i
    let bs : Nat → Bool := fun j => if h : j < 7 then occ ⟨j, h⟩ else false
    have h1 : rawMask = (List.range 7).foldl (fun acc j => if bs j then acc ||| (1 <<< j) else acc) 0 := by
      unfold rawMask
      have aux : ∀ (xs : List Nat) (init : Nat),
          xs.foldl (fun acc j => if h : j < 7 then (if occ ⟨j, h⟩ then acc ||| (1 <<< j) else acc) else acc) init =
          xs.foldl (fun acc j => if bs j then acc ||| (1 <<< j) else acc) init := by
        intro xs; induction xs with
        | nil => intro _; rfl
        | cons a r ih =>
          intro init; simp only [List.foldl_cons]
          have he : (if h : a < 7 then (if occ ⟨a, h⟩ then init ||| (1 <<< a) else init) else init) =
              (if bs a then init ||| (1 <<< a) else init) := by by_cases ha : a < 7 <;> simp [bs, ha]
          rw [he]; exact ih _
      exact aux (List.range 7) 0
    rw [h1, bit_test_fold bs (List.range 7) i.val List.nodup_range]
    have hmem : (List.range 7).contains i.val = true := by simp [List.contains_eq_mem, List.mem_range, i.isLt]
    rw [hmem, Bool.true_and]; simp [bs, i.isLt]
  -- Pick rotation r < 7 attaining bestRot7 rawMask (direct foldl proof, zero decide)
  have hbest_ex : ∃ r : Fin 7, rot7Mask r.val rawMask = bestRot7 rawMask := by
    have aux2 : ∀ (l : List Nat) (b : Nat),
        let res := l.foldl (fun acc rr => if rot7Mask rr rawMask < acc then rot7Mask rr rawMask else acc) b
        res = b ∨ ∃ x ∈ l, rot7Mask x rawMask = res := by
      intro l; induction l with
      | nil => intro b; exact .inl rfl
      | cons u t iht =>
        intro b
        simp only [List.foldl_cons]
        by_cases hlt : rot7Mask u rawMask < b
        · simp only [hlt, ↓reduceIte]
          rcases iht (rot7Mask u rawMask) with he | ⟨x, hx, hxe⟩
          · exact .inr ⟨u, List.mem_cons_self, he.symm⟩
          · exact .inr ⟨x, List.mem_cons_of_mem _ hx, hxe⟩
        · simp only [hlt, ↓reduceIte]
          rcases iht b with he | ⟨x, hx, hxe⟩
          · exact .inl he
          · exact .inr ⟨x, List.mem_cons_of_mem _ hx, hxe⟩
    have h0 := aux2 (List.range 7) rawMask
    rcases h0 with heq | ⟨rv, hrv, heq⟩
    · refine ⟨⟨0, by omega⟩, ?_⟩
      change rot7Mask 0 rawMask = bestRot7 rawMask
      have hbest_eq : bestRot7 rawMask = rawMask := heq
      rw [hbest_eq]
      apply Nat.eq_of_testBit_eq; intro k
      by_cases hk : k < 7
      · have hrot0 : ∀ (l : List Nat) (init : Nat), (∀ i ∈ l, i < 7) →
            ((l.foldl (fun acc i => if ((rawMask >>> i) &&& 1) == 1 then acc ||| (1 <<< ((i + 0) % 7)) else acc) init).testBit k) =
            (init.testBit k || (l.contains k && rawMask.testBit k)) := by
          intro l; induction l with
          | nil => intro init _; simp
          | cons a t iht =>
            intro init hal
            have ha7 := hal a List.mem_cons_self
            have hmod : (a + 0) % 7 = a := by omega
            simp only [List.foldl_cons, hmod, List.contains_cons,
              iht _ (fun x hx => hal x (List.mem_cons_of_mem _ hx))]
            rw [bit_eq_testBit]
            cases hba : rawMask.testBit a
            · simp only [Bool.false_eq_true, ↓reduceIte]
              by_cases hka : k = a
              · subst hka; simp [hba]
              · simp [beq_false_of_ne hka]
            · simp only [↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft]
              by_cases hka : k = a
              · subst hka; simp [hba]
              · have hzero : (decide (a ≤ k) && Nat.testBit 1 (k - a)) = false := by
                  by_cases hle : a ≤ k
                  · have hlt : 1 < 2 ^ (k - a) := Nat.one_lt_pow (by omega) (by omega)
                    simp [hle, Nat.testBit_lt_two_pow hlt]
                  · simp [hle]
                simp [hzero, beq_false_of_ne hka]
        have := hrot0 (List.range 7) 0 (fun i hi => List.mem_range.mp hi)
        unfold rot7Mask; rw [this]
        simp [List.contains_eq_mem, List.mem_range, hk]
      · have h1 : rot7Mask 0 rawMask < 2 ^ k := by
          have := fold_or_lt_pow (fun i => ((rawMask >>> i) &&& 1) == 1) 7 (List.range 7) 0
            (fun i hi => List.mem_range.mp hi) (by decide)
          have he0 : rot7Mask 0 rawMask = (List.range 7).foldl (fun acc i => if ((rawMask >>> i) &&& 1) == 1 then acc ||| (1 <<< i) else acc) 0 := by
            unfold rot7Mask
            have : ∀ (l : List Nat) (init : Nat), (∀ i ∈ l, i < 7) →
                l.foldl (fun acc i => if ((rawMask >>> i) &&& 1) == 1 then acc ||| (1 <<< ((i + 0) % 7)) else acc) init =
                l.foldl (fun acc i => if ((rawMask >>> i) &&& 1) == 1 then acc ||| (1 <<< i) else acc) init := by
              intro l; induction l with
              | nil => intro _ _; rfl
              | cons a t iht => intro init hal; simp only [List.foldl_cons, show (a + 0) % 7 = a by have := hal a List.mem_cons_self; omega]; exact iht _ (fun x hx => hal x (List.mem_cons_of_mem _ hx))
            exact this _ 0 (fun i hi => List.mem_range.mp hi)
          exact Nat.lt_of_lt_of_le (he0 ▸ this) (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt hk))
        have h2 : rawMask < 2 ^ k := Nat.lt_of_lt_of_le hraw_lt (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt hk))
        rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
    · exact ⟨⟨rv, List.mem_range.mp hrv⟩, heq⟩
  obtain ⟨r, hr⟩ := hbest_ex
  let mRep := bestRot7 rawMask
  have hm_mem : mRep ∈ anti7Reps := by
    have hm := List.all_eq_true.mp anti7_all_rot_covered rawMask (List.mem_range.mpr hraw_lt)
    simp only [List.contains_eq_mem] at hm
    exact of_decide_eq_true hm
  obtain ⟨hmask_val, hcheck, hidx⟩ := lookupAnti7Cert_ok mRep hm_mem
  -- Define rotated map f' j := f ((j + 7 - r) % 7)
  let f' : Fin 7 → Fin n := fun j => f ⟨(j.val + 7 - r.val) % 7, Nat.mod_lt _ (by omega)⟩
  have hfe' : ∀ i j : Fin 7, anti7AdjB i.val j.val = true → G (f' i) (f' j) := fun i j ha =>
    hfe _ _ (anti7_rot_adj r i j ha)
  have hrot_trace : ∀ (v : Fin n) (i : Fin 7),
      trace7 G f' v = B7Mask i.val ↔
      trace7 G f v = B7Mask ((i.val + 7 - r.val) % 7) := by
    intro v i
    have hbit_rel : ∀ j : Fin 7,
        (((trace7 G f' v >>> j.val) &&& 1) == 1) =
        (((trace7 G f v >>> ((j.val + 7 - r.val) % 7)) &&& 1) == 1) := by
      intro j
      rw [trace7_bit G f' v j, trace7_bit G f v ⟨(j.val + 7 - r.val) % 7, Nat.mod_lt _ (by omega)⟩]
    have hB_rel : ∀ j : Fin 7,
        (((B7Mask i.val >>> j.val) &&& 1) == 1) =
        (((B7Mask ((i.val + 7 - r.val) % 7) >>> ((j.val + 7 - r.val) % 7)) &&& 1) == 1) :=
      fun j => anti7_rot_B7 r i j
    have hlt_eq : ∀ x y : Nat, x < 128 → y < 128 →
        (∀ j : Fin 7, (((x >>> j.val) &&& 1) == 1) = (((y >>> j.val) &&& 1) == 1)) → x = y := by
      intro x y hx hy hb; apply Nat.eq_of_testBit_eq; intro k
      by_cases hk : k < 7
      · simpa [Nat.testBit, Nat.and_comm] using hb ⟨k, hk⟩
      · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt hk))),
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt hk)))]
    constructor
    · intro he
      refine hlt_eq _ _ (trace7_lt G f v) (anti7_B_lt ⟨(i.val + 7 - r.val) % 7, Nat.mod_lt _ (by omega)⟩) (fun k => ?_)
      let j : Fin 7 := ⟨(k.val + r.val) % 7, Nat.mod_lt _ (by omega)⟩
      have hj : (j.val + 7 - r.val) % 7 = k.val := anti7_rot_inv r k
      have h1 := hbit_rel j; rw [he, hB_rel j, hj] at h1; exact h1.symm
    · intro he
      refine hlt_eq _ _ (trace7_lt G f' v) (anti7_B_lt i) (fun j => ?_)
      rw [hbit_rel j, he, ← hB_rel j]
  have hrot_bit : ∀ i : Fin 7,
      (((mRep >>> i.val) &&& 1) == 1) = (((rawMask >>> ((i.val + 7 - r.val) % 7)) &&& 1) == 1) := by
    have hrot_tb : ∀ (l : List Nat) (init : Nat) (k : Nat),
        (∀ j ∈ l, j < 7) → k < 7 →
        (((l.foldl (fun acc j => if ((rawMask >>> j) &&& 1) == 1 then acc ||| (1 <<< ((j + r.val) % 7)) else acc) init).testBit k)) =
        (init.testBit k || (l.contains ((k + 7 - r.val) % 7) && rawMask.testBit ((k + 7 - r.val) % 7))) := by
      intro l; induction l with
      | nil => intro init k _ _; simp
      | cons a t iht =>
        intro init k hal hk
        have ha7 := hal a List.mem_cons_self
        simp only [List.foldl_cons, List.contains_cons,
          iht _ k (fun x hx => hal x (List.mem_cons_of_mem _ hx)) hk]
        have htb : ∀ x j, (((x >>> j) &&& 1) == 1) = x.testBit j := fun x j => by simp [Nat.testBit, Nat.and_comm]
        rw [htb]
        have hiff : (a + r.val) % 7 = k ↔ (k + 7 - r.val) % 7 = a := by
          have hr7 := r.isLt; constructor <;> intro h <;> omega
        cases hba : rawMask.testBit a
        · simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hka : (k + 7 - r.val) % 7 = a
          · rw [hka]; simp [hba]
          · simp [beq_false_of_ne hka]
        · simp only [↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft]
          have hbit_eq : (decide ((a + r.val) % 7 ≤ k) && Nat.testBit 1 (k - (a + r.val) % 7)) =
              ((k + 7 - r.val) % 7 == a) := by
            by_cases hka : (k + 7 - r.val) % 7 = a
            · have heq : (a + r.val) % 7 = k := hiff.mpr hka
              rw [heq, hka]; simp
            · have hne : (a + r.val) % 7 ≠ k := fun h => hka (hiff.mp h)
              simp only [beq_false_of_ne hka]
              by_cases hle : (a + r.val) % 7 ≤ k
              · have hlt : 1 < 2 ^ (k - (a + r.val) % 7) := Nat.one_lt_pow (by omega) (by omega)
                simp [hle, Nat.testBit_lt_two_pow hlt]
              · simp [hle]
          rw [hbit_eq]
          by_cases hka : (k + 7 - r.val) % 7 = a
          · rw [hka]; simp [hba]
          · simp [beq_false_of_ne hka]
    intro i
    dsimp only [mRep]; rw [← hr]
    have htb : ∀ x j, (((x >>> j) &&& 1) == 1) = x.testBit j := fun x j => by simp [Nat.testBit, Nat.and_comm]
    rw [htb, htb]
    unfold rot7Mask
    rw [hrot_tb (List.range 7) 0 i.val (fun j hj => List.mem_range.mp hj) i.isLt]
    have hlt7 : (i.val + 7 - r.val) % 7 < 7 := Nat.mod_lt _ (by omega)
    simp [List.contains_eq_mem, List.mem_range, hlt7]
  refine anti7_excluded_rep G hs w hw hK4 hstrict f' (fun j => hfp _) hfe'
    (lookupAnti7Cert mRep) hcheck hidx ?_ ?_
  · intro i ⟨v, hwv, hv⟩
    have hv' := (hrot_trace v i).mp hv
    have hb := hrot_bit i
    rw [hmask_val]
    have hrb := hraw_bit ⟨(i.val + 7 - r.val) % 7, Nat.mod_lt _ (by omega)⟩
    have hocc : occ ⟨(i.val + 7 - r.val) % 7, Nat.mod_lt _ (by omega)⟩ = true := by
      classical simp [occ]; exact ⟨v, hwv, hv'⟩
    rw [hocc] at hrb; rw [hrb] at hb; exact beq_iff_eq.mp hb
  · intro i hb1
    have hb := hrot_bit i
    rw [hmask_val] at hb1
    have hrb := hraw_bit ⟨(i.val + 7 - r.val) % 7, Nat.mod_lt _ (by omega)⟩
    rw [hb1] at hb; simp only [beq_self_eq_true] at hb
    rw [← hb] at hrb
    have hocc : occ ⟨(i.val + 7 - r.val) % 7, Nat.mod_lt _ (by omega)⟩ = true := by
      simpa using hrb.symm
    classical simp only [occ, decide_eq_true_eq] at hocc
    obtain ⟨v, hwv, hv'⟩ := hocc
    exact ⟨v, hwv, (hrot_trace v i).mpr hv'⟩

end Anti7Sound
end BrandtK5
