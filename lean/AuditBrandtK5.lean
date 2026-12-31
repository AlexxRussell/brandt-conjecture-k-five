module
public import BrandtK5.Defs
public import BrandtK5.RW
public import BrandtK5.Anti7
public import BrandtK5.Sun
public import BrandtK5.Rank3
public import BrandtK5.BadIndices
public import BrandtK5.Sharpness
public import BrandtK5.Rank4

/-!
Independent audit module for Brandt's conjecture at clique order 5:
unfolds `Simple`, `CliqueFree 5`, `BindLeThree`, `M3Ge`, and `K4Part_sharp`
to Lean `Init` primitives (no custom wrappers in theorem types) and prints
axioms for every exported theorem.
-/
@[expose] public section
namespace AuditBrandtK5

open BrandtK5

/-- Fully unfolded Woodall binding number bound `bind(G) <= 3` for every finite
    nonempty simple `K_5`-free graph (zero custom definitions in the type). -/
theorem audit_brandt_k5_unfolded {n : Nat} (G : Fin n → Fin n → Prop)
    (hirr : ∀ u, ¬ G u u)
    (hsym : ∀ u v, G u v → G v u)
    (hk5 : ∀ f : Fin 5 → Fin n, ¬ (∀ i j : Fin 5, i ≠ j → G (f i) (f j)))
    (hn : 0 < n) :
    ∃ X : Fin n → Bool,
      (∃ x, X x = true) ∧
      (∃ y, ∀ x, X x = true → ¬ G x y) ∧
      (∃ N : Fin n → Bool,
        (∀ v, (∃ x, X x = true ∧ G x v) ↔ N v = true) ∧
        ((List.finRange n).map (fun v => if N v then 1 else 0)).sum ≤
          3 * ((List.finRange n).map (fun v => if X v then 1 else 0)).sum) := by
  obtain ⟨X, hXne, ⟨y, hy⟩, hbd⟩ := brandt_k5 G ⟨hirr, hsym⟩ hk5 hn
  exact ⟨X, hXne, ⟨y, fun x hx hxy => hy ⟨x, hx, hxy⟩⟩,
    ⟨nbrsB G X, fun v => (mem_nbrsB_iff G X v).symm, hbd⟩⟩

/-- Fully unfolded weighted `M_3` formulation of Brandt's conjecture at `k = 5`. -/
theorem audit_brandt_k5_weighted_unfolded {n : Nat} (G : Fin n → Fin n → Prop)
    (hirr : ∀ u, ¬ G u u)
    (hsym : ∀ u v, G u v → G v u)
    (hk5 : ∀ f : Fin 5 → Fin n, ¬ (∀ i j : Fin 5, i ≠ j → G (f i) (f j)))
    (w : Fin n → Nat)
    (hw : 0 < ((List.finRange n).map w).sum) :
    ∃ X Y : Fin n → Bool,
      (∀ v, X v = true → 0 < w v) ∧
      (∀ v, Y v = true → 0 < w v) ∧
      (∃ x, X x = true) ∧
      (∃ y, Y y = true) ∧
      (∀ x y, X x = true → Y y = true → ¬ G x y) ∧
      3 * ((List.finRange n).map (fun v => if X v then w v else 0)).sum +
        ((List.finRange n).map (fun v => if Y v then w v else 0)).sum ≥
        ((List.finRange n).map w).sum := by
  obtain ⟨X, Y, ⟨hXp, hYp, hXne, hYne, hno⟩, hsc⟩ :=
    brandt_k5_weighted G ⟨hirr, hsym⟩ ((K5Free_iff_CliqueFree5 ⟨hirr, hsym⟩).mpr hk5) w hw
  exact ⟨X, Y, hXp, hYp, hXne, hYne, hno, hsc⟩

/-- Fully unfolded unweighted `M_3` formulation (`bind = 3` complement dual). -/
theorem audit_brandt_k5_M3_unfolded {n : Nat} (G : Fin n → Fin n → Prop)
    (hirr : ∀ u, ¬ G u u)
    (hsym : ∀ u v, G u v → G v u)
    (hk5 : ∀ f : Fin 5 → Fin n, ¬ (∀ i j : Fin 5, i ≠ j → G (f i) (f j)))
    (hn : 0 < n) :
    ∃ X Y : Fin n → Bool,
      (∃ x, X x = true) ∧
      (∃ y, Y y = true) ∧
      (∀ x y, X x = true → Y y = true → ¬ G x y) ∧
      3 * ((List.finRange n).map (fun v => if X v then 1 else 0)).sum +
        ((List.finRange n).map (fun v => if Y v then 1 else 0)).sum ≥ n := by
  obtain ⟨X, Y, ⟨_, _, hXne, hYne, hno⟩, hsc⟩ := brandt_k5_M3 G ⟨hirr, hsym⟩ hk5 hn
  have htot : totalW (fun (_ : Fin n) => 1) = n := by
    unfold totalW
    have aux : ∀ xs : List (Fin n), (xs.map (fun _ => (1 : Nat))).sum = xs.length := by
      intro xs; induction xs with | nil => simp | cons _ r ih => simp [ih]; omega
    rw [aux, List.length_finRange]
  exact ⟨X, Y, hXne, hYne, hno, by
    change 3 * ((List.finRange n).map (fun v => if X v then 1 else 0)).sum +
      ((List.finRange n).map (fun v => if Y v then 1 else 0)).sum ≥ totalW (fun _ => 1) at hsc
    omega⟩

/-- Fully unfolded sharpness theorem on balanced complete 4-partite graphs `K_{m,m,m,m}`. -/
theorem audit_K4Part_sharp_unfolded (m : Nat) (hm : 1 ≤ m) :
    let G : Fin (4 * m) → Fin (4 * m) → Prop := fun u v => u.val % 4 ≠ v.val % 4
    (∀ u, ¬ G u u) ∧
    (∀ u v, G u v → G v u) ∧
    (∀ f : Fin 5 → Fin (4 * m), ¬ (∀ i j : Fin 5, i ≠ j → G (f i) (f j))) ∧
    (∀ X Y : Fin (4 * m) → Bool,
      (∃ x, X x = true) → (∃ y, Y y = true) →
      (∀ x y, X x = true → Y y = true → ¬ G x y) →
      3 * ((List.finRange (4 * m)).map (fun v => if X v then 1 else 0)).sum +
        ((List.finRange (4 * m)).map (fun v => if Y v then 1 else 0)).sum ≤ 4 * m) ∧
    (∃ X : Fin (4 * m) → Bool,
      (∃ x, X x = true) ∧
      (∃ y, ∀ x, X x = true → ¬ G x y) ∧
      (∃ N : Fin (4 * m) → Bool,
        (∀ v, (∃ x, X x = true ∧ G x v) ↔ N v = true) ∧
        ((List.finRange (4 * m)).map (fun v => if N v then 1 else 0)).sum =
          3 * ((List.finRange (4 * m)).map (fun v => if X v then 1 else 0)).sum)) := by
  obtain ⟨⟨hirr, hsym⟩, hk5, _, hup, ⟨X, hXne, ⟨y, hy⟩, heq⟩⟩ := K4Part_sharp m hm
  exact ⟨hirr, hsym, hk5,
    fun X Y hXne hYne hno => hup X Y ⟨fun _ _ => Nat.zero_lt_one, fun _ _ => Nat.zero_lt_one, hXne, hYne, hno⟩,
    ⟨X, hXne, ⟨y, fun x hx hxy => hy ⟨x, hx, hxy⟩⟩,
      ⟨nbrsB (K4Part m) X, fun v => (mem_nbrsB_iff (K4Part m) X v).symm, heq⟩⟩⟩

/-- Concrete sharpness witness on `K_4 = K_{1,1,1,1}`. -/
theorem audit_K4_sharp :
    let G : Fin 4 → Fin 4 → Prop := fun u v => u.val ≠ v.val
    (∀ f : Fin 5 → Fin 4, ¬ (∀ i j : Fin 5, i ≠ j → G (f i) (f j))) ∧
    (∃ X : Fin 4 → Bool, (∃ x, X x = true) ∧ (∃ y, ∀ x, X x = true → ¬ G x y) ∧
      (∃ N : Fin 4 → Bool, (∀ v, (∃ x, X x = true ∧ G x v) ↔ N v = true) ∧
        ((List.finRange 4).map (fun v => if N v then 1 else 0)).sum =
          3 * ((List.finRange 4).map (fun v => if X v then 1 else 0)).sum)) := by
  have h := audit_K4Part_sharp_unfolded 1 (Nat.le_refl 1)
  exact ⟨by intro f hf; exact h.2.2.1 f (fun i j hij => by have := hf i j hij; dsimp only; omega),
    by
      obtain ⟨X, hXne, ⟨y, hy⟩, ⟨N, hN, hcard⟩⟩ := h.2.2.2.2
      exact ⟨X, hXne, ⟨y, fun x hx hxy => hy x hx (by dsimp only; omega)⟩,
        ⟨N, fun v => by
          have hv := hN v
          exact ⟨fun ⟨x, hx, hxv⟩ => hv.mp ⟨x, hx, by dsimp only; omega⟩,
            fun hNv => let ⟨x, hx, hxv⟩ := hv.mpr hNv; ⟨x, hx, by dsimp only at hxv; omega⟩⟩, hcard⟩⟩⟩

/-- Fully unfolded weighted rank-3 theorem (`K_4`-free graphs satisfy `9|X|+3|Y| >= 4W`). -/
theorem audit_rank3_weighted_unfolded {n : Nat} (G : Fin n → Fin n → Prop)
    (hirr : ∀ u, ¬ G u u)
    (hsym : ∀ u v, G u v → G v u)
    (w : Fin n → Nat)
    (hw : 0 < ((List.finRange n).map w).sum)
    (hk4 : ∀ f : Fin 4 → Fin n, (∀ i, 0 < w (f i)) → ¬ (∀ i j : Fin 4, i ≠ j → G (f i) (f j))) :
    ∃ X Y : Fin n → Bool,
      (∀ v, X v = true → 0 < w v) ∧
      (∀ v, Y v = true → 0 < w v) ∧
      (∃ x, X x = true) ∧
      (∃ y, Y y = true) ∧
      (∀ x y, X x = true → Y y = true → ¬ G x y) ∧
      9 * ((List.finRange n).map (fun v => if X v then w v else 0)).sum +
        3 * ((List.finRange n).map (fun v => if Y v then w v else 0)).sum ≥
        4 * ((List.finRange n).map w).sum := by
  obtain ⟨X, Y, ⟨hXp, hYp, hXne, hYne, hno⟩, hsc⟩ :=
    rank3_weighted G ⟨hirr, hsym⟩ w hw (fun a b c d ha hb hc hd e12 e13 e14 e23 e24 e34 => by
      let f : Fin 4 → Fin n := fun i => match i.val with | 0 => a | 1 => b | 2 => c | _ => d
      refine hk4 f (fun i => by match i with | ⟨0, _⟩ => exact ha | ⟨1, _⟩ => exact hb | ⟨2, _⟩ => exact hc | ⟨3, _⟩ => exact hd)
        (fun i j hij => ?_)
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hij
      | ⟨0, _⟩, ⟨1, _⟩ => exact e12
      | ⟨0, _⟩, ⟨2, _⟩ => exact e13
      | ⟨0, _⟩, ⟨3, _⟩ => exact e14
      | ⟨1, _⟩, ⟨0, _⟩ => exact hsym _ _ e12
      | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hij
      | ⟨1, _⟩, ⟨2, _⟩ => exact e23
      | ⟨1, _⟩, ⟨3, _⟩ => exact e24
      | ⟨2, _⟩, ⟨0, _⟩ => exact hsym _ _ e13
      | ⟨2, _⟩, ⟨1, _⟩ => exact hsym _ _ e23
      | ⟨2, _⟩, ⟨2, _⟩ => exact absurd rfl hij
      | ⟨2, _⟩, ⟨3, _⟩ => exact e34
      | ⟨3, _⟩, ⟨0, _⟩ => exact hsym _ _ e14
      | ⟨3, _⟩, ⟨1, _⟩ => exact hsym _ _ e24
      | ⟨3, _⟩, ⟨2, _⟩ => exact hsym _ _ e34
      | ⟨3, _⟩, ⟨3, _⟩ => exact absurd rfl hij)
  exact ⟨X, Y, hXp, hYp, hXne, hYne, hno, hsc⟩

/-- Audit wrapper for the weighted triangle-free bound. -/
theorem audit_tf_eligible_pair {n : Nat} (G : Fin n → Fin n → Prop) (hs : Simple G)
    (w : Fin n → Nat) (hw : 0 < totalW w)
    (htf : ∀ a b c, 0 < w a → 0 < w b → 0 < w c → G a b → G a c → G b c → False) :
    ∃ X Y : BSet n, EligibleIndep G w X Y ∧ 3 * sumW w X + sumW w Y ≥ 2 * totalW w :=
  tf_eligible_pair G hs w hw htf

end AuditBrandtK5

#print axioms BrandtK5.tf_list_lemma
#print axioms BrandtK5.tf_eligible_pair
#print axioms BrandtK5.anti7_excluded
#print axioms BrandtK5.red_triangle_free
#print axioms BrandtK5.rank3_weighted
#print axioms BrandtK5.Uset_indep
#print axioms BrandtK5.not_three_bad
#print axioms BrandtK5.not_four_bad
#print axioms BrandtK5.badCount_le_two
#print axioms BrandtK5.red_k4_free
#print axioms BrandtK5.K4Part_sharp
#print axioms BrandtK5.brandt_k5_weighted
#print axioms BrandtK5.brandt_k5_M3
#print axioms BrandtK5.brandt_k5
#print axioms AuditBrandtK5.audit_brandt_k5_unfolded
#print axioms AuditBrandtK5.audit_brandt_k5_weighted_unfolded
#print axioms AuditBrandtK5.audit_brandt_k5_M3_unfolded
#print axioms AuditBrandtK5.audit_K4Part_sharp_unfolded
#print axioms AuditBrandtK5.audit_K4_sharp
#print axioms AuditBrandtK5.audit_rank3_weighted_unfolded
#print axioms AuditBrandtK5.audit_tf_eligible_pair
