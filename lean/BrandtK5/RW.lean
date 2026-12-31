module
public import BrandtK5.Defs

/-! Self-contained Weighted Robertshaw-Woodall List Lemma and triangle-free
    consequence (Section 1 of the weighted rank-3 proof). Pure `Init`. -/
@[expose] public section
namespace BrandtK5

section RWSection

/-- Number of positions in `L` adjacent to `v` in `J`. -/
noncomputable def posSeen {n : Nat} (J : Rel n) (L : List (Fin n)) (v : Fin n) : Nat :=
  cardB (fun (i : Fin L.length) => adjB J v (L.get i))

/-- Double counting `∑_{i} wdeg J w (L.get i) = ∑_{v} w v * posSeen J L v`. -/
theorem sum_wdeg_eq_sum_posSeen' {n : Nat} (J : Rel n) (hs : Simple J) (w : Fin n → Nat)
    (L : List (Fin n)) :
    (L.map (fun u => wdeg J w u)).sum =
    ((List.finRange n).map (fun v => w v * posSeen J L v)).sum := by
  have lcong : ∀ {α : Type} (xs : List α) (f g : α → Nat),
      (∀ x ∈ xs, f x = g x) → (xs.map f).sum = (xs.map g).sum := by
    intro α xs f g h; induction xs with
    | nil => rfl
    | cons a r ih =>
      simp only [List.map_cons, List.sum_cons, h a List.mem_cons_self,
        ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
  have lmul : ∀ {α : Type} (xs : List α) (c : Nat) (f : α → Nat),
      (xs.map (fun x => c * f x)).sum = c * (xs.map f).sum := by
    intro α xs c f; induction xs with
    | nil => simp
    | cons a r ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]
  have hL : (L.map (fun u => wdeg J w u)).sum =
      ((List.finRange L.length).map (fun i =>
        ((List.finRange n).map (fun v => if adjB J (L.get i) v then w v else 0)).sum)).sum := by
    have hmap : L = (List.finRange L.length).map (fun i => L.get i) := by
      apply List.ext_getElem
      · simp [List.length_finRange]
      · intro k h1 h2; simp [List.getElem_map, List.getElem_finRange]
    exact (congrArg (fun xs => (xs.map (fun u => wdeg J w u)).sum) hmap).trans (by
      rw [List.map_map])
  rw [hL, list_double_count]
  refine lcong _ _ _ (fun v _ => ?_)
  unfold posSeen cardB sumW
  rw [← lmul]
  refine lcong _ _ _ (fun i _ => ?_)
  have heq : adjB J (L.get i) v = adjB J v (L.get i) := by
    cases h1 : adjB J (L.get i) v <;> cases h2 : adjB J v (L.get i)
    · rfl
    · exact False.elim (((adjB_false_iff J _ _).mp h1) (hs.2 _ _ ((adjB_iff J _ _).mp h2)))
    · exact False.elim (((adjB_false_iff J _ _).mp h2) (hs.2 _ _ ((adjB_iff J _ _).mp h1)))
    · rfl
  rw [heq]; simp only [List.get_eq_getElem]
  cases adjB J v L[i.val] <;> simp

/-- Independent subset of positions in a list `L`. -/
def IndepPos {n : Nat} (J : Rel n) (L : List (Fin n)) (A : BSet L.length) : Prop :=
  ∀ i j, A i = true → A j = true → ¬ J (L.get i) (L.get j)

/-- Union-intersection inequality for a nonempty family of maximum independent sets
    of size `k` in a finite graph where every independent set has size at most `k`. -/
theorem union_inter_ge_2k {m : Nat} (G : Rel m) (k : Nat)
    (hmax : ∀ I : BSet m, IsIndep G I → cardB I ≤ k)
    (sets : List (BSet m)) (hne : sets ≠ [])
    (hvalid : ∀ B ∈ sets, IsIndep G B ∧ cardB B = k) :
    let U : BSet m := fun i => sets.any (fun B => B i)
    let I : BSet m := fun i => sets.all (fun B => B i)
    2 * k ≤ cardB U + cardB I := by
  induction sets with
  | nil => exact False.elim (hne rfl)
  | cons B r ih =>
    by_cases hr : r = []
    · subst hr
      obtain ⟨_, hBk⟩ := hvalid B List.mem_cons_self
      have hU : cardB (fun i => [B].any (fun C => C i)) = cardB B :=
        sumW_congr _ (fun i => by simp)
      have hI : cardB (fun i => [B].all (fun C => C i)) = cardB B :=
        sumW_congr _ (fun i => by simp)
      omega
    · obtain ⟨hBind, hBk⟩ := hvalid B List.mem_cons_self
      have hih := ih hr (fun C hC => hvalid C (List.mem_cons_of_mem _ hC))
      let Ur : BSet m := fun i => r.any (fun C => C i)
      let Ir : BSet m := fun i => r.all (fun C => C i)
      have hUeq : cardB (fun i => (B :: r).any (fun C => C i)) = cardB (setUnion B Ur) :=
        sumW_congr _ (fun i => by simp [Ur, setUnion])
      have hIeq : cardB (fun i => (B :: r).all (fun C => C i)) = cardB (setInter B Ir) :=
        sumW_congr _ (fun i => by simp [Ir, setInter])
      let Cset : BSet m := setUnion Ir (setInter B Ur)
      have hCind : IsIndep G Cset := fun x y hx hy => by
        have hIr_in : ∀ z, Ir z = true → ∀ D ∈ r, D z = true := fun z hz D hD =>
          List.all_eq_true.mp hz D hD
        have hUr_in : ∀ z, Ur z = true → ∃ D ∈ r, D z = true := fun z hz =>
          List.any_eq_true.mp hz
        simp only [Cset, setUnion, setInter, Bool.or_eq_true, Bool.and_eq_true] at hx hy
        rcases hx with hx | ⟨hxB, hxU⟩ <;> rcases hy with hy | ⟨hyB, hyU⟩
        · obtain ⟨D, hD⟩ := List.exists_mem_of_ne_nil r hr
          exact (hvalid D (List.mem_cons_of_mem _ hD)).1 x y (hIr_in x hx D hD) (hIr_in y hy D hD)
        · obtain ⟨D, hD, hyD⟩ := hUr_in y hyU
          exact (hvalid D (List.mem_cons_of_mem _ hD)).1 x y (hIr_in x hx D hD) hyD
        · obtain ⟨D, hD, hxD⟩ := hUr_in x hxU
          exact (hvalid D (List.mem_cons_of_mem _ hD)).1 x y hxD (hIr_in y hy D hD)
        · exact hBind x y hxB hyB
      have hCle : cardB Cset ≤ k := hmax Cset hCind
      have hIr_sub_Ur : ∀ z, Ir z = true → Ur z = true := fun z hz => by
        obtain ⟨D, hD⟩ := List.exists_mem_of_ne_nil r hr
        exact List.any_eq_true.mpr ⟨D, hD, List.all_eq_true.mp hz D hD⟩
      have hinc1 : cardB Cset + cardB (setInter Ir (setInter B Ur)) =
          cardB Ir + cardB (setInter B Ur) := sumW_union_add_inter _ Ir (setInter B Ur)
      have hinc2 : cardB (setInter Ir (setInter B Ur)) = cardB (setInter B Ir) :=
        sumW_congr _ (fun z => by
          cases h1 : Ir z
          · simp [setInter, h1]
          · cases h2 : B z
            · simp [setInter, h2]
            · simp [setInter, h1, h2, hIr_sub_Ur z h1])
      have hinc3 : cardB (setUnion B Ur) + cardB (setInter B Ur) =
          cardB B + cardB Ur := sumW_union_add_inter _ B Ur
      change 2 * k ≤ cardB Ur + cardB Ir at hih
      dsimp only
      omega

/-- Enumerate all `BSet m` values as a list. -/
def allBSets : (m : Nat) → List (BSet m)
  | 0 => [fun i => False.elim (by exact Nat.not_lt_zero i.val i.isLt)]
  | m + 1 =>
    let prev := allBSets m
    prev.map (fun S (i : Fin (m + 1)) =>
      if h : i.val < m then S ⟨i.val, h⟩ else false) ++
    prev.map (fun S (i : Fin (m + 1)) =>
      if h : i.val < m then S ⟨i.val, h⟩ else true)

theorem mem_allBSets : ∀ (m : Nat) (S : BSet m), S ∈ allBSets m := by
  intro m; induction m with
  | zero =>
    intro S; simp only [allBSets, List.mem_singleton]
    funext i; exact False.elim (Nat.not_lt_zero i.val i.isLt)
  | succ m ih =>
    intro S
    let S0 : BSet m := fun i => S ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    have hm := ih S0
    cases hb : S ⟨m, Nat.lt_succ_self m⟩
    · apply List.mem_append.mpr; left
      refine List.mem_map.mpr ⟨S0, hm, ?_⟩
      funext i
      by_cases h : i.val < m
      · simp [h, S0]
      · have he : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.ge_of_not_lt h))
        simp [he, hb]
    · apply List.mem_append.mpr; right
      refine List.mem_map.mpr ⟨S0, hm, ?_⟩
      funext i
      by_cases h : i.val < m
      · simp [h, S0]
      · have he : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.ge_of_not_lt h))
        simp [he, hb]

/-- Maximal triangle-free graph property taking `hJS : ∀ a b, J a b → S a = true ∧ S b = true`. -/
theorem max_tf_nbr_eq_of_supp {n : Nat} {J : Rel n} (hs : Simple J) (htf : TriangleFree J)
    {S : BSet n}
    (hJS : ∀ a b, J a b → S a = true ∧ S b = true)
    (hmax : ∀ u v, S u = true → S v = true → u ≠ v → ¬ J u v → ∃ z, S z = true ∧ J u z ∧ J v z)
    {u v : Fin n} (hSu : S u = true) (hnuv : ¬ J u v)
    (hsub : ∀ x, J u x → J v x) : ∀ x, J u x ↔ J v x := by
  intro x
  refine ⟨hsub x, fun hvx => Classical.byContradiction (fun hnux => ?_)⟩
  by_cases hux : u = x
  · exact hnuv (hux ▸ hs.2 _ _ hvx)
  · have hSx := (hJS v x hvx).2
    obtain ⟨z, _, huz, hxz⟩ := hmax u x hSu hSx hux hnux
    exact htf v x z hvx (hsub z huz) hxz

/-- Helper: restrict an independent set of size `≥ k + 2` on `L ++ [v, x, y]`
    to an independent `k`-set inside `L` avoiding `N(v)` and `N(x)`. -/
private theorem extend_list_extract {n : Nat} {J : Rel n} (_hs : Simple J)
    (L : List (Fin n)) (k : Nat)
    (hno : ∀ A : BSet L.length, IndepPos J L A → cardB A ≤ k)
    (v x y : Fin n) (hvy : J v y) (hxy : J x y)
    (hbig : ∃ A' : BSet (L ++ [v, x, y]).length, IndepPos J (L ++ [v, x, y]) A' ∧ k + 2 ≤ cardB A') :
    ∃ A : BSet L.length, IndepPos J L A ∧ cardB A = k ∧
      (∀ i, A i = true → ¬ J v (L.get i) ∧ ¬ J x (L.get i)) := by
  obtain ⟨A', hA'ind, hA'card⟩ := hbig
  let L' := L ++ [v, x, y]
  have hlen : L'.length = L.length + 3 := by simp [L']
  let i0 : Fin L'.length := ⟨L.length, by simp [L']⟩
  let i1 : Fin L'.length := ⟨L.length + 1, by simp [L']⟩
  let i2 : Fin L'.length := ⟨L.length + 2, by simp [L']⟩
  have hg0 : L'.get i0 = v := by simp [L', i0, List.get_eq_getElem]
  have hg1 : L'.get i1 = x := by simp [L', i1, List.get_eq_getElem]
  have hg2 : L'.get i2 = y := by simp [L', i2, List.get_eq_getElem]
  let A : BSet L.length := fun i => A' ⟨i.val, by have hi := i.isLt; rw [hlen]; omega⟩
  have hAind : IndepPos J L A := fun i j hi hj => by
    have hi' : i.val < L'.length := by have := i.isLt; omega
    have hj' : j.val < L'.length := by have := j.isLt; omega
    have hgi : L'.get ⟨i.val, hi'⟩ = L.get i := by
      simp [L', List.get_eq_getElem, i.isLt]
    have hgj : L'.get ⟨j.val, hj'⟩ = L.get j := by
      simp [L', List.get_eq_getElem, j.isLt]
    rw [← hgi, ← hgj]
    exact hA'ind ⟨i.val, hi'⟩ ⟨j.val, hj'⟩ hi hj
  have hAle : cardB A ≤ k := hno A hAind
  have hsplit : cardB A' = cardB A + (if A' i0 then 1 else 0) + (if A' i1 then 1 else 0) + (if A' i2 then 1 else 0) := by
    have hsnoc : ∀ m (f : Fin (m + 1) → Nat),
        ((List.finRange (m + 1)).map f).sum =
        ((List.finRange m).map (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)).sum + f ⟨m, Nat.lt_succ_self m⟩ := by
      intro m f
      rw [List.finRange_succ_last, List.map_append, List.sum_append, List.map_map]
      rfl
    have hrew : ∀ m1 m2 (he : m1 = m2) (f : Fin m2 → Nat),
        ((List.finRange m2).map f).sum = ((List.finRange m1).map (fun i => f ⟨i.val, he ▸ i.isLt⟩)).sum := by
      intro m1 m2 he f; subst he; rfl
    unfold cardB sumW
    rw [hrew (L.length + 3) L'.length hlen.symm]
    rw [hsnoc (L.length + 2), hsnoc (L.length + 1), hsnoc L.length]
  have hnot_both02 : ¬ (A' i0 = true ∧ A' i2 = true) := fun ⟨h0, h2⟩ =>
    hA'ind i0 i2 h0 h2 (by rw [hg0, hg2]; exact hvy)
  have hnot_both12 : ¬ (A' i1 = true ∧ A' i2 = true) := fun ⟨h1, h2⟩ =>
    hA'ind i1 i2 h1 h2 (by rw [hg1, hg2]; exact hxy)
  have hi0 : A' i0 = true := by
    cases h0 : A' i0 <;> cases h1 : A' i1 <;> cases h2 : A' i2
    all_goals first | rfl | (exact False.elim (by simp [h0, h1, h2] at hsplit; omega)) | (exact False.elim (hnot_both02 ⟨h0, h2⟩)) | (exact False.elim (hnot_both12 ⟨h1, h2⟩))
  have hi1 : A' i1 = true := by
    cases h0 : A' i0 <;> cases h1 : A' i1 <;> cases h2 : A' i2
    all_goals first | rfl | (exact False.elim (by simp [h0, h1, h2] at hsplit; omega)) | (exact False.elim (hnot_both02 ⟨h0, h2⟩)) | (exact False.elim (hnot_both12 ⟨h1, h2⟩))
  have hAeq : cardB A = k := by
    cases h2 : A' i2
    · simp only [hi0, hi1, h2, Bool.false_eq_true, ↓reduceIte] at hsplit; omega
    · exact False.elim (hnot_both02 ⟨hi0, h2⟩)
  refine ⟨A, hAind, hAeq, fun i hi => ?_⟩
  have hi' : i.val < L'.length := by have := i.isLt; simp [L']; omega
  have hgi : L'.get ⟨i.val, hi'⟩ = L.get i := by
    simp [L', List.get_eq_getElem, i.isLt]
  refine ⟨fun h => hA'ind i0 ⟨i.val, hi'⟩ hi0 hi (by rw [hg0, hgi]; exact h),
          fun h => hA'ind i1 ⟨i.val, hi'⟩ hi1 hi (by rw [hg1, hgi]; exact h)⟩

/-- Helper: `cardB` of a `BSet` with one extra `true` bit increases by 1. -/
private theorem cardB_insert_false {m : Nat} (A : BSet m) (i : Fin m) (hAi : A i = false) :
    cardB (setUnion A (singletonB i)) = cardB A + 1 := by
  unfold cardB
  rw [sumW_union_disj (fun _ => 1) (fun j ⟨h1, h2⟩ => by
    simp only [singletonB, decide_eq_true_eq] at h2; rw [h2, hAi] at h1; cases h1)]
  rw [sumW_singleton]

/-- Weighted List Lemma (Section 1 of `alpha3_complete.md`). -/
theorem tf_list_lemma {n : Nat} (J : Rel n) (hs : Simple J) (htf : TriangleFree J)
    (w : Fin n → Nat) (hw : 0 < totalW w)
    (hJS : ∀ u v, J u v → 0 < w u ∧ 0 < w v)
    (hmax_tf : ∀ u v, 0 < w u → 0 < w v → u ≠ v → ¬ J u v → ∃ z, 0 < w z ∧ J u z ∧ J v z)
    (hdeg : ∀ v, 0 < w v → totalW w < 3 * wdeg J w v) :
    ∃ (k : Nat) (L : List (Fin n)),
      1 ≤ k ∧ L.length = 3 * k - 1 ∧
      (∀ i : Fin L.length, 0 < w (L.get i)) ∧
      (∀ A : BSet L.length, IndepPos J L A → cardB A ≤ k) ∧
      (∀ v, 0 < w v → posSeen J L v ≤ k) ∧
      (∀ v, 0 < w v → posSeen J L v = k →
        ∃ i : Fin L.length, ∀ u, J v u ↔ J (L.get i) u) ∧
      (L.map (fun u => wdeg J w u)).sum +
        sumW w (fun v => decide (0 < w v) && !decide (posSeen J L v = k)) ≤ k * totalW w ∧
      (∀ k' (L' : List (Fin n)), 1 ≤ k' → L'.length = 3 * k' - 1 →
        (∀ i : Fin L'.length, 0 < w (L'.get i)) →
        (∀ A : BSet L'.length, IndepPos J L' A → cardB A ≤ k') → k' ≤ k) := by
  have hS_ex : ∃ u v : Fin n, 0 < w u ∧ 0 < w v ∧ J u v := by
    obtain ⟨u, _, hwu⟩ := exists_mem_pos_of_sumW_pos w (A := allB n) (by rwa [sumW_all])
    have hd := hdeg u hwu
    have hpos : 0 < sumW w (nbrB J u) := by unfold wdeg at hd; omega
    obtain ⟨v, hvu, hwv⟩ := exists_mem_pos_of_sumW_pos w hpos
    exact ⟨u, v, hwu, hwv, (adjB_iff J u v).mp hvu⟩
  -- Property Good k: there exists a list of length 3*k - 1 on support with α(L) ≤ k
  let Good (k : Nat) : Prop :=
    1 ≤ k ∧ ∃ L : List (Fin n), L.length = 3 * k - 1 ∧
      (∀ i : Fin L.length, 0 < w (L.get i)) ∧
      (∀ A : BSet L.length, IndepPos J L A → cardB A ≤ k)
  have hGood1 : Good 1 := by
    obtain ⟨u, v, hwu, hwv, huv⟩ := hS_ex
    refine ⟨by omega, [u, v], by rfl, fun i => ?_, fun A hA => ?_⟩
    · match i with
      | ⟨0, _⟩ => exact hwu
      | ⟨1, _⟩ => exact hwv
    · let i0 : Fin 2 := ⟨0, by decide⟩
      let i1 : Fin 2 := ⟨1, by decide⟩
      have hnot : ¬ (A i0 = true ∧ A i1 = true) := fun ⟨h0, h1⟩ => hA i0 i1 h0 h1 huv
      unfold cardB sumW
      change (if A i0 then 1 else 0) + ((if A i1 then 1 else 0) + 0) ≤ 1
      cases h0 : A i0 <;> cases h1 : A i1 <;> simp_all
  have hbd : ∀ k, Good k → k ≤ totalW w := by
    rintro k ⟨hk1, L, hlen, hLpos, hno⟩
    have hpos_le : ∀ v, 0 < w v → posSeen J L v ≤ k := fun v _ =>
      hno (fun i => adjB J v (L.get i)) (fun i j hi hj =>
        htf v (L.get i) (L.get j) ((adjB_iff J v _).mp hi) ((adjB_iff J v _).mp hj))
    have hdc := sum_wdeg_eq_sum_posSeen' J hs w L
    have hlo : (3 * k - 1) * (totalW w + 1) ≤ 3 * (L.map (fun u => wdeg J w u)).sum := by
      have lmul : ∀ {α : Type} (xs : List α) (c : Nat) (f : α → Nat),
          c * (xs.map f).sum = (xs.map (fun x => c * f x)).sum := by
        intro α xs c f; induction xs with
        | nil => simp
        | cons a r ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]
      have lconst : ∀ {α : Type} (xs : List α) (c : Nat),
          (xs.map (fun _ => c)).sum = c * xs.length := by
        intro α xs c; induction xs with
        | nil => simp
        | cons _ r ih => simp [ih, Nat.mul_succ]; omega
      have lle : ∀ {α : Type} (xs : List α) (f g : α → Nat),
          (∀ x ∈ xs, f x ≤ g x) → (xs.map f).sum ≤ (xs.map g).sum := by
        intro α xs f g h; induction xs with
        | nil => simp
        | cons a r ih =>
          simp only [List.map_cons, List.sum_cons]
          have := h a List.mem_cons_self
          have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx)); omega
      have hheq : L.length = (L.map (fun u => wdeg J w u)).length := (List.length_map _).symm
      rw [lmul, ← hlen, Nat.mul_comm L.length, ← lconst L (totalW w + 1)]
      refine lle L _ _ (fun u hu => ?_)
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp hu
      rw [← hi]; have := hdeg (L.get i) (hLpos i); omega
    have hhi : ((List.finRange n).map (fun v => w v * posSeen J L v)).sum ≤ k * totalW w := by
      have h1 := sumW_const_bound w (allB n) (posSeen J L) k (fun v _ hwv => hpos_le v hwv)
      rw [sumW_all] at h1
      have heq : ((List.finRange n).map (fun v => if allB n v then w v * posSeen J L v else 0)).sum =
          ((List.finRange n).map (fun v => w v * posSeen J L v)).sum :=
        congrArg List.sum (List.map_congr_left (fun v _ => by simp [allB]))
      rw [heq] at h1; exact h1
    have hmul : (3 * k - 1) * (totalW w + 1) ≤ 3 * k * totalW w := by
      have h3k : 3 * (k * totalW w) = 3 * k * totalW w := (Nat.mul_assoc 3 k (totalW w)).symm
      omega
    have h1 : 3 * k * (totalW w + 1) = 3 * k * totalW w + 3 * k := Nat.mul_succ _ _
    have h2 : (3 * k - 1) * (totalW w + 1) + (totalW w + 1) = 3 * k * (totalW w + 1) := by
      have hk_eq : (3 * k - 1).succ = 3 * k := by omega
      rw [← Nat.succ_mul, hk_eq]
    have h3 : 3 * k ≤ totalW w + 1 := by
      have : (3 * k - 1) * (totalW w + 1) + 3 * k ≤ (3 * k - 1) * (totalW w + 1) + (totalW w + 1) := by omega
      omega
    omega
  obtain ⟨k, ⟨hk1, L, hlen, hLpos, hno⟩, hmaxk⟩ := exists_max_nat Good (totalW w) ⟨1, hGood1⟩ hbd
  have hpos_le : ∀ v, 0 < w v → posSeen J L v ≤ k := fun v _ =>
    hno (fun i => adjB J v (L.get i)) (fun i j hi hj =>
      htf v (L.get i) (L.get j) ((adjB_iff J v _).mp hi) ((adjB_iff J v _).mp hj))
  refine ⟨k, L, hk1, hlen, hLpos, hno, hpos_le, ?_, ?_, fun k' L' hk' hlen' hLp' hno' => hmaxk k' ⟨hk', L', hlen', hLp', hno'⟩⟩
  · -- Full vertex neighborhood equality
    intro v hwv hfull
    by_cases hmem : ∃ i : Fin L.length, L.get i = v
    · obtain ⟨i, hi⟩ := hmem; exact ⟨i, fun u => by rw [hi]⟩
    · have hne_lbl : ∀ i : Fin L.length, L.get i ≠ v := fun i e => hmem ⟨i, e⟩
      let D : BSet L.length := fun i => !adjB J v (L.get i)
      have hDcard : cardB D = 2 * k - 1 := by
        have hpart := sumW_add_compl (fun _ => 1) (fun (i : Fin L.length) => adjB J v (L.get i))
        have htot : totalW (fun (_ : Fin L.length) => 1) = L.length := by
          unfold totalW
          have aux : ∀ xs : List (Fin L.length), (xs.map (fun _ => (1 : Nat))).sum = xs.length := by
            intro xs; induction xs with | nil => simp | cons _ r ih => simp [ih]; omega
          rw [aux, List.length_finRange]
        change posSeen J L v + cardB D = totalW (fun (_ : Fin L.length) => 1) at hpart
        omega
      -- Helper: for any x with 0 < w x, x ≠ v, ¬ J v x, there is an indep k-set A ⊆ D avoiding N(x)
      have hext : ∀ x : Fin n, 0 < w x → x ≠ v → ¬ J v x →
          ∃ A : BSet L.length, IndepPos J L A ∧ cardB A = k ∧ SubB A D ∧
            (∀ i, A i = true → ¬ J x (L.get i)) := by
        intro x hwx hxv hnvx
        obtain ⟨y, hwy, hvy, hxy⟩ := hmax_tf v x hwv hwx hxv.symm hnvx
        have hnot_good : ¬ Good (k + 1) := fun hg => by have := hmaxk (k + 1) hg; omega
        have hbig : ∃ A' : BSet (L ++ [v, x, y]).length,
            IndepPos J (L ++ [v, x, y]) A' ∧ k + 2 ≤ cardB A' := by
          apply Classical.byContradiction; intro hno'
          refine hnot_good ⟨by omega, L ++ [v, x, y], by simp [hlen]; omega, fun i => ?_, fun A' hA' => ?_⟩
          · by_cases hi : i.val < L.length
            · have : (L ++ [v, x, y]).get i = L.get ⟨i.val, hi⟩ := by
                simp [List.get_eq_getElem, hi]
              rw [this]; exact hLpos ⟨i.val, hi⟩
            · have hpos : i.val = L.length ∨ i.val = L.length + 1 ∨ i.val = L.length + 2 := by
                have := i.isLt; simp at this; omega
              rcases hpos with hp | hp | hp
              · have : (L ++ [v, x, y]).get i = v := by simp [List.get_eq_getElem, hp]
                rw [this]; exact hwv
              · have : (L ++ [v, x, y]).get i = x := by simp [List.get_eq_getElem, hp]
                rw [this]; exact hwx
              · have : (L ++ [v, x, y]).get i = y := by simp [List.get_eq_getElem, hp]
                rw [this]; exact hwy
          · by_cases hgt : k + 2 ≤ cardB A'
            · exact False.elim (hno' ⟨A', hA', hgt⟩)
            · omega
        obtain ⟨A, hAind, hAcard, hAno⟩ := extend_list_extract hs L k hno v x y hvy hxy hbig
        refine ⟨A, hAind, hAcard, fun i hi => ?_, fun i hi => (hAno i hi).2⟩
        simp only [D, Bool.not_eq_true']
        exact (adjB_false_iff J v (L.get i)).mpr (hAno i hi).1
      -- Build the list F of all indep k-sets inside D
      let Gpos : Rel L.length := fun i j => J (L.get i) (L.get j)
      let isOk (A : BSet L.length) : Prop := IndepPos J L A ∧ cardB A = k ∧ SubB A D
      let F : List (BSet L.length) := by
        classical exact (allBSets L.length).filter (fun A => decide (isOk A))
      have hmemF : ∀ A : BSet L.length, A ∈ F ↔ isOk A := fun A => by
        classical simp [F, mem_allBSets L.length A]
      -- Every position i ∈ D belongs to some A ∈ F
      have hcov : ∀ i : Fin L.length, D i = true → ∃ A ∈ F, A i = true := fun i hi => by
        have hnvx : ¬ J v (L.get i) := (adjB_false_iff J v (L.get i)).mp (by
          simp only [D, Bool.not_eq_true'] at hi; exact hi)
        obtain ⟨A, hAind, hAcard, hAD, hAnoX⟩ := hext (L.get i) (hLpos i) (hne_lbl i) hnvx
        refine ⟨A, (hmemF A).mpr ⟨hAind, hAcard, hAD⟩, Classical.byContradiction (fun hni => ?_)⟩
        have hAf : A i = false := by cases h : A i <;> simp_all
        have hA'ind : IndepPos J L (setUnion A (singletonB i)) := fun a b ha hb => by
          simp only [setUnion, singletonB, Bool.or_eq_true, decide_eq_true_eq] at ha hb
          rcases ha with ha | rfl <;> rcases hb with hb | rfl
          · exact hAind a b ha hb
          · exact fun h => hAnoX a ha (hs.2 _ _ h)
          · exact hAnoX b hb
          · exact hs.1 _
        have hA'card := cardB_insert_false A i hAf
        have hle := hno _ hA'ind
        omega
      -- D is nonempty since 2*k - 1 ≥ 1
      obtain ⟨iD, hiD⟩ : NonemptyB D := by
        have hpos : 0 < sumW (fun _ => 1) D := by change 0 < cardB D; omega
        obtain ⟨i, hi, _⟩ := exists_mem_pos_of_sumW_pos _ hpos
        exact ⟨i, hi⟩
      have hFne : F ≠ [] := by
        obtain ⟨A, hAF, _⟩ := hcov iD hiD
        intro he; rw [he] at hAF; cases hAF
      have hui := union_inter_ge_2k Gpos k (fun I hI => hno I hI) F hFne
        (fun A hAF => ⟨((hmemF A).mp hAF).1, ((hmemF A).mp hAF).2.1⟩)
      have hU_le : cardB (fun i => F.any (fun A => A i)) ≤ 2 * k - 1 := by
        rw [← hDcard]
        refine sumW_le_of_sub _ (fun i hi => ?_)
        obtain ⟨A, hAF, hAi⟩ := List.any_eq_true.mp hi
        exact ((hmemF A).mp hAF).2.2 i hAi
      have hIpos : 0 < cardB (fun i => F.all (fun A => A i)) := by dsimp only at hui; omega
      obtain ⟨uPos, huAll, _⟩ := exists_mem_pos_of_sumW_pos _ hIpos
      have huD : D uPos = true := by
        obtain ⟨A, hAF⟩ := List.exists_mem_of_ne_nil F hFne
        exact ((hmemF A).mp hAF).2.2 uPos (List.all_eq_true.mp huAll A hAF)
      have hnv_u : ¬ J v (L.get uPos) := (adjB_false_iff J v (L.get uPos)).mp (by
        simp only [D, Bool.not_eq_true'] at huD; exact huD)
      have hsub_nbr : ∀ x, J (L.get uPos) x → J v x := fun x hux => by
        apply Classical.byContradiction; intro hnvx
        have hwx := (hJS _ _ hux).2
        have hxv : x ≠ v := fun e => hnv_u (hs.2 _ _ (e ▸ hux))
        obtain ⟨A, hAind, hAcard, hAD, hAnoX⟩ := hext x hwx hxv hnvx
        have huA : A uPos = true := List.all_eq_true.mp huAll A ((hmemF A).mpr ⟨hAind, hAcard, hAD⟩)
        exact hAnoX uPos huA (hs.2 _ _ hux)
      refine ⟨uPos, fun u => (max_tf_nbr_eq_of_supp (S := fun v => decide (0 < w v)) hs htf
        (fun a b h => ⟨decide_eq_true (hJS a b h).1, decide_eq_true (hJS a b h).2⟩)
        (fun a b ha hb hne hn => by
          obtain ⟨z, hz, haz, hbz⟩ := hmax_tf a b (of_decide_eq_true ha) (of_decide_eq_true hb) hne hn
          exact ⟨z, decide_eq_true hz, haz, hbz⟩)
        (decide_eq_true (hLpos uPos)) (fun h => hnv_u (hs.2 _ _ h)) hsub_nbr u).symm⟩
  · -- Degree sum bound: ∑ d_J(v_i) + b ≤ k * m
    rw [sum_wdeg_eq_sum_posSeen' J hs w L]
    let NonFull : BSet n := fun v => decide (0 < w v) && !decide (posSeen J L v = k)
    have hsplit : ((List.finRange n).map (fun v => w v * posSeen J L v)).sum + sumW w NonFull ≤ k * totalW w := by
      have ladd : ∀ xs : List (Fin n),
          (xs.map (fun v => w v * posSeen J L v)).sum + (xs.map (fun v => if NonFull v then w v else 0)).sum =
          (xs.map (fun v => w v * posSeen J L v + if NonFull v then w v else 0)).sum := by
        intro xs; induction xs with | nil => simp | cons a r ih => simp only [List.map_cons, List.sum_cons]; omega
      have hle : ∀ xs : List (Fin n),
          (xs.map (fun v => w v * posSeen J L v + if NonFull v then w v else 0)).sum ≤
          (xs.map (fun v => k * w v)).sum := by
        intro xs; induction xs with
        | nil => simp
        | cons a r ih =>
          simp only [List.map_cons, List.sum_cons]
          have ha : w a * posSeen J L a + (if NonFull a then w a else 0) ≤ k * w a := by
            by_cases hwa : 0 < w a
            · have hp := hpos_le a hwa
              by_cases hf : posSeen J L a = k
              · simp [NonFull, hwa, hf, Nat.mul_comm]
              · have hlt : posSeen J L a + 1 ≤ k := by omega
                simp only [NonFull, decide_eq_true hwa, Bool.true_and, decide_eq_false hf,
                  Bool.not_false, ↓reduceIte]
                have h1 : w a * (posSeen J L a + 1) = w a * posSeen J L a + w a := Nat.mul_succ _ _
                have h2 : w a * (posSeen J L a + 1) ≤ w a * k := Nat.mul_le_mul_left _ hlt
                rw [Nat.mul_comm k (w a)]; omega
            · have : w a = 0 := by omega
              simp [this]
          omega
      have hmul : ((List.finRange n).map (fun v => k * w v)).sum = k * totalW w := by
        unfold totalW
        have aux : ∀ xs : List (Fin n), (xs.map (fun v => k * w v)).sum = k * (xs.map w).sum := by
          intro xs; induction xs with | nil => simp | cons a r ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]
        exact aux _
      change ((List.finRange n).map (fun v => w v * posSeen J L v)).sum +
        ((List.finRange n).map (fun v => if NonFull v then w v else 0)).sum ≤ k * totalW w
      rw [ladd, ← hmul]
      exact hle _
    exact hsplit

/-- Weighted triangle-free consequence (Section 1 of `alpha3_complete.md`):
    every nonempty triangle-free graph on the support of `w` has a nonempty
    independent set `Y` on support with `3 * |N_G(Y) ∩ supp| <= |V| + |Y|`. -/
theorem tf_consequence {n : Nat} (G : Rel n) (hs : Simple G) (w : Fin n → Nat)
    (hw : 0 < totalW w)
    (htf : ∀ a b c, 0 < w a → 0 < w b → 0 < w c → G a b → G a c → G b c → False) :
    ∃ Y : BSet n, (∀ v, Y v = true → 0 < w v) ∧ NonemptyB Y ∧ IsIndep G Y ∧
      3 * sumW w (fun v => decide (0 < w v) && nbrsB G Y v) ≤ totalW w + sumW w Y := by
  let S : BSet n := fun v => decide (0 < w v)
  let R : Rel n := fun u v => G u v ∧ 0 < w u ∧ 0 < w v
  have hRs : Simple R := ⟨fun v h => hs.1 v h.1, fun u v h => ⟨hs.2 u v h.1, h.2.2, h.2.1⟩⟩
  have hRtf : TriangleFree R := fun a b c h1 h2 h3 =>
    htf a b c h1.2.1 h1.2.2 h2.2.2 h1.1 h2.1 h3.1
  have hRS : ∀ u v, R u v → S u = true ∧ S v = true := fun u v h =>
    ⟨decide_eq_true h.2.1, decide_eq_true h.2.2⟩
  obtain ⟨J, hJs, hJtf, hRJ, hJS, hJmax⟩ := exists_maximal_tf_ext R hRs hRtf S hRS
  have hJS' : ∀ u v, J u v → 0 < w u ∧ 0 < w v := fun u v h => by
    have := hJS u v h; exact ⟨of_decide_eq_true this.1, of_decide_eq_true this.2⟩
  have hJmax' : ∀ u v, 0 < w u → 0 < w v → u ≠ v → ¬ J u v → ∃ z, 0 < w z ∧ J u z ∧ J v z :=
    fun u v hu hv hne hnot => by
      obtain ⟨z, hz, huz, hvz⟩ := hJmax u v (decide_eq_true hu) (decide_eq_true hv) hne hnot
      exact ⟨z, of_decide_eq_true hz, huz, hvz⟩
  by_cases hlow : ∃ v : Fin n, 0 < w v ∧ 3 * wdeg J w v ≤ totalW w
  · obtain ⟨v, hwv, hdv⟩ := hlow
    refine ⟨singletonB v, fun u hu => by simp [singletonB] at hu; rwa [hu],
      ⟨v, by simp [singletonB]⟩,
      fun a b ha hb => by simp [singletonB] at ha hb; rw [ha, hb]; exact hs.1 v, ?_⟩
    have hle : sumW w (fun u => decide (0 < w u) && nbrsB G (singletonB v) u) ≤ wdeg J w v := by
      refine sumW_le_of_sub_pos w (fun u hwu hu => ?_)
      simp only [Bool.and_eq_true, decide_eq_true_eq, mem_nbrsB_iff, singletonB] at hu
      obtain ⟨_, x, rfl, hxu⟩ := hu
      exact (adjB_iff J x u).mpr (hRJ x u ⟨hxu, hwv, hwu⟩)
    omega
  · have hdeg : ∀ v, 0 < w v → totalW w < 3 * wdeg J w v := fun v hwv => by
      by_cases hle : 3 * wdeg J w v ≤ totalW w
      · exact False.elim (hlow ⟨v, hwv, hle⟩)
      · omega
    obtain ⟨k, L, hk1, hlen, hLpos, _, _, hfull, hsum_le, _⟩ :=
      tf_list_lemma J hJs hJtf w hw hJS' hJmax' hdeg
    let T (i : Fin L.length) : BSet n := by
      classical exact fun v => decide (0 < w v) && decide (∀ u, J v u ↔ J (L.get i) u)
    let Full : BSet n := fun v => decide (0 < w v) && decide (posSeen J L v = k)
    let NonFull : BSet n := fun v => decide (0 < w v) && !decide (posSeen J L v = k)
    have hfull_sum : sumW w Full ≤ ((List.finRange L.length).map (fun i => sumW w (T i))).sum := by
      have hsub : ∀ v, w v * (if Full v then 1 else 0) ≤
          ((List.finRange L.length).map (fun i => if T i v then w v else 0)).sum := fun v => by
        cases hf : Full v
        · simp
        · simp only [↓reduceIte, Nat.mul_one]
          simp only [Full, Bool.and_eq_true, decide_eq_true_eq] at hf
          obtain ⟨i, hi⟩ := hfull v hf.1 hf.2
          have hTv : T i v = true := by classical simp [T, hf.1, hi]
          have aux : ∀ xs : List (Fin L.length), i ∈ xs →
              w v ≤ (xs.map (fun j => if T j v then w v else 0)).sum := by
            intro xs hm; induction xs with
            | nil => cases hm
            | cons a r ih =>
              simp only [List.map_cons, List.sum_cons]
              rcases List.mem_cons.mp hm with rfl | hr
              · simp [hTv]
              · have := ih hr; omega
          exact aux (List.finRange L.length) (List.mem_finRange i)
      have h1 : sumW w Full = ((List.finRange n).map (fun v => w v * (if Full v then 1 else 0))).sum := by
        unfold sumW; congr 1; apply List.map_congr_left; intro v _; cases Full v <;> simp
      have h2 : ((List.finRange L.length).map (fun i => sumW w (T i))).sum =
          ((List.finRange n).map (fun v => ((List.finRange L.length).map (fun i => if T i v then w v else 0)).sum)).sum := by
        unfold sumW; exact list_double_count (List.finRange L.length) (List.finRange n) _
      rw [h1, h2]
      have aux : ∀ xs : List (Fin n),
          (xs.map (fun v => w v * (if Full v then 1 else 0))).sum ≤
          (xs.map (fun v => ((List.finRange L.length).map (fun i => if T i v then w v else 0)).sum)).sum := by
        intro xs; induction xs with
        | nil => simp
        | cons a r ih => simp only [List.map_cons, List.sum_cons]; have := hsub a; omega
      exact aux _
    have hpart : sumW w Full + sumW w NonFull = totalW w := by
      have aux : ∀ xs : List (Fin n),
          (xs.map (fun v => if Full v then w v else 0)).sum +
          (xs.map (fun v => if NonFull v then w v else 0)).sum =
          (xs.map w).sum := by
        intro xs; induction xs with
        | nil => simp
        | cons a r ih =>
          simp only [List.map_cons, List.sum_cons]
          by_cases hwa : 0 < w a
          · by_cases hf : posSeen J L a = k
            · have hF : Full a = true := by simp [Full, hwa, hf]
              have hNF : NonFull a = false := by simp [NonFull, hwa, hf]
              rw [hF, hNF]; simp; omega
            · have hF : Full a = false := by simp [Full, hwa, hf]
              have hNF : NonFull a = true := by simp [NonFull, hwa, hf]
              rw [hF, hNF]; simp; omega
          · have h0 : w a = 0 := by omega
            simp [h0]; exact ih
      exact aux _
    have hsum_ineq : ((List.finRange L.length).map (fun i => 3 * wdeg J w (L.get i) - totalW w)).sum ≤
        ((List.finRange L.length).map (fun i => sumW w (T i))).sum := by
      have hmap : L = (List.finRange L.length).map (fun i => L.get i) := by
        apply List.ext_getElem
        · simp [List.length_finRange]
        · intro j h1 h2; simp [List.getElem_map, List.getElem_finRange]
      have hLsum : ((List.finRange L.length).map (fun i => wdeg J w (L.get i))).sum =
          (L.map (fun u => wdeg J w u)).sum :=
        ((congrArg (fun xs => (xs.map (fun u => wdeg J w u)).sum) hmap).trans (by rw [List.map_map]; rfl)).symm
      have h3 : ((List.finRange L.length).map (fun i => 3 * wdeg J w (L.get i) - totalW w)).sum +
          L.length * totalW w = 3 * ((List.finRange L.length).map (fun i => wdeg J w (L.get i))).sum := by
        have aux : ∀ xs : List (Fin L.length),
            (xs.map (fun i => 3 * wdeg J w (L.get i) - totalW w)).sum + xs.length * totalW w =
            3 * (xs.map (fun i => wdeg J w (L.get i))).sum := by
          intro xs; induction xs with
          | nil => simp
          | cons a r ih =>
            have ha := hdeg (L.get a) (hLpos a)
            change (3 * wdeg J w (L.get a) - totalW w) + (r.map (fun i => 3 * wdeg J w (L.get i) - totalW w)).sum +
              (r.length + 1) * totalW w = 3 * (wdeg J w (L.get a) + (r.map (fun i => wdeg J w (L.get i))).sum)
            have hstep : (r.length + 1) * totalW w = r.length * totalW w + totalW w := Nat.succ_mul _ _
            rw [hstep, Nat.mul_add]
            omega
        have := aux (List.finRange L.length)
        rwa [List.length_finRange] at this
      have h4 : L.length * totalW w + totalW w = 3 * k * totalW w := by
        have hk_eq : (3 * k - 1).succ = 3 * k := by omega
        rw [hlen, ← Nat.succ_mul, hk_eq]
      have hsum_le' : (L.map (fun u => wdeg J w u)).sum + sumW w NonFull ≤ k * totalW w := hsum_le
      have hkm : 3 * (k * totalW w) = 3 * k * totalW w := (Nat.mul_assoc 3 k (totalW w)).symm
      rw [hLsum] at h3
      have h3le : 3 * (L.map (fun u => wdeg J w u)).sum + 3 * sumW w NonFull ≤ 3 * k * totalW w := by
        rw [← hkm]; omega
      omega
    have hex_i : ∃ i : Fin L.length, 3 * wdeg J w (L.get i) - totalW w ≤ sumW w (T i) := by
      apply Classical.byContradiction; intro hno
      have aux : ∀ xs : List (Fin L.length), xs ≠ [] →
          (∀ i ∈ xs, sumW w (T i) < 3 * wdeg J w (L.get i) - totalW w) →
          (xs.map (fun i => sumW w (T i))).sum <
          (xs.map (fun i => 3 * wdeg J w (L.get i) - totalW w)).sum := by
        intro xs hne hlt; induction xs with
        | nil => exact False.elim (hne rfl)
        | cons a r ih =>
          simp only [List.map_cons, List.sum_cons]
          have ha := hlt a List.mem_cons_self
          by_cases hr : r = []
          · subst hr; simp; omega
          · have := ih hr (fun i hi => hlt i (List.mem_cons_of_mem _ hi)); omega
      have hne : List.finRange L.length ≠ [] := by
        intro he
        have hlen0 : L.length = 0 := by simpa [List.length_finRange] using congrArg List.length he
        omega
      have hlt_sum := aux (List.finRange L.length) hne (fun i _ => by
        by_cases hle : 3 * wdeg J w (L.get i) - totalW w ≤ sumW w (T i)
        · exact False.elim (hno ⟨i, hle⟩)
        · omega)
      omega
    obtain ⟨i, hi⟩ := hex_i
    refine ⟨T i, fun v hv => by classical simp [T] at hv; exact hv.1,
      ⟨L.get i, by classical simp [T]; exact hLpos i⟩,
      fun a b ha hb hab => ?_, ?_⟩
    · classical simp [T] at ha hb
      have hJ : J a b := hRJ a b ⟨hab, ha.1, hb.1⟩
      have h1 : J (L.get i) b := (ha.2 b).mp hJ
      have h2 : J b b := (hb.2 b).mpr h1
      exact hJs.1 b h2
    · have hle : sumW w (fun v => decide (0 < w v) && nbrsB G (T i) v) ≤ wdeg J w (L.get i) := by
        refine sumW_le_of_sub_pos w (fun v hwv hv => ?_)
        simp only [Bool.and_eq_true, decide_eq_true_eq, mem_nbrsB_iff] at hv
        obtain ⟨_, x, hxT, hxv⟩ := hv
        classical simp [T] at hxT
        have hJx : J x v := hRJ x v ⟨hxv, hxT.1, hwv⟩
        exact (adjB_iff J (L.get i) v).mpr ((hxT.2 v).mp hJx)
      omega

/-- Direct weighted eligible-pair corollary for triangle-free graphs:
    `3 * |X| + |Y| >= 2 * |V|` with `Y` independent. -/
theorem tf_eligible_pair {n : Nat} (G : Rel n) (hs : Simple G) (w : Fin n → Nat)
    (hw : 0 < totalW w)
    (htf : ∀ a b c, 0 < w a → 0 < w b → 0 < w c → G a b → G a c → G b c → False) :
    ∃ X Y : BSet n, EligibleIndep G w X Y ∧ 3 * sumW w X + sumW w Y ≥ 2 * totalW w := by
  obtain ⟨Y, hYpos, hYne, hYind, hbd⟩ := tf_consequence G hs w hw htf
  let N : BSet n := fun v => decide (0 < w v) && nbrsB G Y v
  let X : BSet n := fun v => decide (0 < w v) && !nbrsB G Y v
  have hpart : sumW w X + sumW w N = totalW w := by
    have aux : ∀ xs : List (Fin n),
        (xs.map (fun v => if X v then w v else 0)).sum +
        (xs.map (fun v => if N v then w v else 0)).sum =
        (xs.map w).sum := by
      intro xs; induction xs with
      | nil => simp
      | cons a r ih =>
        simp only [List.map_cons, List.sum_cons]
        by_cases hwa : 0 < w a
        · cases hn : nbrsB G Y a
          · have hX : X a = true := by simp [X, hwa, hn]
            have hN : N a = false := by simp [N, hwa, hn]
            rw [hX, hN]; simp; omega
          · have hX : X a = false := by simp [X, hwa, hn]
            have hN : N a = true := by simp [N, hwa, hn]
            rw [hX, hN]; simp; omega
        · have h0 : w a = 0 := by omega
          simp [h0]; exact ih
    exact aux _
  obtain ⟨y0, hy0⟩ := hYne
  have hy0X : X y0 = true := by
    simp only [X, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
    refine ⟨hYpos y0 hy0, ?_⟩
    cases hh : nbrsB G Y y0
    · rfl
    · obtain ⟨y1, hy1, h10⟩ := (mem_nbrsB_iff G Y y0).mp hh
      exact False.elim (hYind y1 y0 hy1 hy0 h10)
  refine ⟨X, Y, ⟨⟨fun v hv => by simp [X] at hv; exact hv.1, hYpos, ⟨y0, hy0X⟩, ⟨y0, hy0⟩,
    fun x y hx hy hxy => ?_⟩, hYind⟩, by change 3 * sumW w N ≤ totalW w + sumW w Y at hbd; omega⟩
  simp only [X, Bool.and_eq_true, Bool.not_eq_true'] at hx
  have hny : nbrsB G Y x = true := (mem_nbrsB_iff G Y x).mpr ⟨y, hy, hs.2 _ _ hxy⟩
  rw [hx.2] at hny; cases hny

end RWSection
end BrandtK5
