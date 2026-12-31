module
public import BrandtK5.Defs

/-!
Sharpness witness for Brandt's conjecture at clique order 5:
the balanced complete 4-partite graph `K_{m,m,m,m}` (`4 * m` vertices, `m >= 1`)
is simple, `K_5`-free (`CliqueFree 5`), achieves `M_3 = 4 * m` exactly (every
eligible pair satisfies `3 * |X| + |Y| <= 4 * m`, attained by any full part with
`Y = X`), and achieves `bind(K_{m,m,m,m}) = 3`.
Pure `Init`, zero external dependencies.
-/
@[expose] public section
namespace BrandtK5

/-- Complete 4-partite graph `K_{m,m,m,m}` on `Fin (4 * m)`. -/
def K4Part (m : Nat) : Rel (4 * m) :=
  fun u v => u.val % 4 ≠ v.val % 4

theorem K4Part_simple (m : Nat) : Simple (K4Part m) :=
  ⟨fun _ h => h rfl, fun _ _ h he => h he.symm⟩

theorem K4Part_k5Free (m : Nat) : K5Free (K4Part m) := by
  intro a b c d e hab hac had hae hbc hbd hbe hcd hce hde
  unfold K4Part at *
  omega

theorem K4Part_cliqueFree5 (m : Nat) : CliqueFree (K4Part m) 5 :=
  (K5Free_iff_CliqueFree5 (K4Part_simple m)).mp (K4Part_k5Free m)

/-- Every part `partB m r` (`r : Fin 4`) consists of vertices with `v % 4 = r`. -/
def partB (m : Nat) (r : Fin 4) : BSet (4 * m) :=
  fun v => decide (v.val % 4 = r.val)

theorem cardB_partB (m : Nat) (r : Fin 4) : cardB (partB m r) = m := by
  have aux : ∀ k : Nat,
      ((List.range (4 * k)).map (fun v => if v % 4 = r.val then 1 else 0)).sum = k := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have hsplit : 4 * (k + 1) = 4 * k + 4 := by omega
      rw [hsplit, List.range_add, List.map_append, List.sum_append, ih]
      have htail : (((List.range 4).map (4 * k + ·)).map (fun v => if v % 4 = r.val then 1 else 0)).sum = 1 := by
        simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
          List.sum_append, List.sum_cons, List.sum_nil]
        have hr : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 := by omega
        rcases hr with h | h | h | h <;> rw [h] <;>
          (have m1 : (4 * k + 1) % 4 = 1 := by omega
           have m2 : (4 * k + 2) % 4 = 2 := by omega
           have m3 : (4 * k + 3) % 4 = 3 := by omega
           simp [m1, m2, m3])
      omega
  have hmap_val : (List.finRange (4 * m)).map Fin.val = List.range (4 * m) := by
    apply List.ext_getElem
    · simp [List.length_finRange, List.length_range]
    · intro i h1 h2; simp
  have hconv : cardB (partB m r) =
      ((List.range (4 * m)).map (fun v => if v % 4 = r.val then 1 else 0)).sum := by
    unfold cardB sumW partB
    have hmap : (List.finRange (4 * m)).map (fun v => if decide (v.val % 4 = r.val) then 1 else 0) =
        ((List.finRange (4 * m)).map Fin.val).map (fun v => if v % 4 = r.val then 1 else 0) := by
      rw [List.map_map]; congr 1; funext v; simp
    rw [hmap, hmap_val]
  rw [hconv, aux m]

/-- `K_{m,m,m,m}` satisfies `M_3 = 4 * m` exactly (both lower and upper bounds),
    and attains `bind(K_{m,m,m,m}) = 3` for every `m >= 1`. -/
theorem K4Part_sharp (m : Nat) (hm : 1 ≤ m) :
    Simple (K4Part m) ∧
    CliqueFree (K4Part m) 5 ∧
    M3Ge (K4Part m) (fun _ => 1) ∧
    (∀ X Y : BSet (4 * m), Eligible (K4Part m) (fun _ => 1) X Y →
      3 * cardB X + cardB Y ≤ 4 * m) ∧
    (∃ X : BSet (4 * m), NonemptyB X ∧ (∃ y, ¬ ∃ x, X x = true ∧ K4Part m x y) ∧
      cardB (nbrsB (K4Part m) X) = 3 * cardB X) := by
  let P0 := partB m 0
  have h0_mem : P0 ⟨0, by omega⟩ = true := by simp [P0, partB]
  have h0_ind : NoEdgeBetween (K4Part m) P0 P0 := by
    intro x y hx hy hxy
    simp only [P0, partB, decide_eq_true_eq] at hx hy
    exact hxy (by omega)
  have hP0_card : cardB P0 = m := cardB_partB m 0
  have htot : totalW (fun (_ : Fin (4 * m)) => 1) = 4 * m := by
    unfold totalW
    have aux : ∀ xs : List (Fin (4 * m)), (xs.map (fun _ => (1 : Nat))).sum = xs.length := by
      intro xs; induction xs with | nil => simp | cons _ r ih => simp [ih]; omega
    rw [aux, List.length_finRange]
  have hM3 : M3Ge (K4Part m) (fun _ => 1) := by
    refine ⟨P0, P0, ⟨fun _ _ => Nat.zero_lt_one, fun _ _ => Nat.zero_lt_one,
      ⟨⟨0, by omega⟩, h0_mem⟩, ⟨⟨0, by omega⟩, h0_mem⟩, h0_ind⟩, ?_⟩
    change 3 * cardB P0 + cardB P0 ≥ totalW (fun (_ : Fin (4 * m)) => 1)
    rw [hP0_card, htot]; omega
  have hupper : ∀ X Y : BSet (4 * m), Eligible (K4Part m) (fun _ => 1) X Y →
      3 * cardB X + cardB Y ≤ 4 * m := by
    rintro X Y ⟨_, _, ⟨x0, hx0⟩, ⟨y0, hy0⟩, hno⟩
    let r : Fin 4 := ⟨x0.val % 4, by omega⟩
    have hYsub : SubB Y (partB m r) := fun y hy => by
      simp only [partB, decide_eq_true_eq]
      exact Classical.byContradiction fun hne => hno x0 y hx0 hy (fun he => hne he.symm)
    have hXsub : SubB X (partB m r) := fun x hx => by
      have hyr : y0.val % 4 = r.val :=
        Classical.byContradiction fun hne => hno x0 y0 hx0 hy0 (fun he => hne he.symm)
      simp only [partB, decide_eq_true_eq]
      exact Classical.byContradiction fun hne => hno x y0 hx hy0 (fun he => hne (he.trans hyr))
    have hXc := sumW_le_of_sub (fun _ => 1) hXsub
    have hYc := sumW_le_of_sub (fun _ => 1) hYsub
    have hrc := cardB_partB m r
    unfold cardB at *; omega
  have hbind : ∃ X : BSet (4 * m), NonemptyB X ∧
      (∃ y, ¬ ∃ x, X x = true ∧ K4Part m x y) ∧
      cardB (nbrsB (K4Part m) X) = 3 * cardB X := by
    refine ⟨P0, ⟨⟨0, by omega⟩, h0_mem⟩, ⟨⟨0, by omega⟩, fun ⟨x, hx, hxy⟩ => h0_ind x _ hx h0_mem hxy⟩, ?_⟩
    have hnbr : ∀ v, nbrsB (K4Part m) P0 v = setCompl P0 v := fun v => by
      apply Bool.eq_iff_iff.mpr
      simp only [mem_nbrsB_iff, setCompl, Bool.not_eq_true', P0, partB, decide_eq_true_eq,
        decide_eq_false_iff_not, K4Part]
      constructor
      · rintro ⟨x, hx, hne⟩ hv; exact hne (hx.trans hv.symm)
      · intro hv; exact ⟨⟨0, by omega⟩, rfl, fun he => hv (by simpa using he.symm)⟩
    have heq := sumW_congr (fun _ => 1) hnbr
    have hpart := sumW_add_compl (fun _ => 1) P0
    unfold cardB at *; omega
  exact ⟨K4Part_simple m, K4Part_cliqueFree5 m, hM3, hupper, hbind⟩

end BrandtK5
