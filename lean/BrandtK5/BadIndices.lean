module
public import BrandtK5.Defs

/-!
Sections 1 and 2 of the proof of Brandt's conjecture at clique order 5:
- Maximal `K_5`-free edge-addition extension.
- Basic weight/degree/common-neighborhood consequences under `3|X| + |Y| < 12*M`.
- Forced independent set `U_{ij;k}` via the 7-vertex `anti-C_7` counting bound.
- Exclusion of 3 and 4 bad indices (exact integer Farkas identity for 4 bad indices).
- Exclusion of red `K_4`s in `O = V \ Q` (`omega(R) <= 3`).
Pure `Init`, zero external dependencies.
-/
@[expose] public section
namespace BrandtK5

private theorem fin4_cov : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
private theorem fin4_cov4 : ∀ x y z w t : Fin 4,
    (x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w) → t = x ∨ t = y ∨ t = z ∨ t = w := by decide
private theorem fin5_filter_len : ∀ p q : Fin 5, p ≠ q →
    ((List.finRange 5).filter (fun i => decide (i ≠ p ∧ i ≠ q))).length = 3 := by decide

/-- Exact `Nat`-scaled counterexample hypothesis (total weight `12 * M`). -/
def Hyp {n : Nat} (G : Rel n) (w : Fin n → Nat) (M : Nat) : Prop :=
  Simple G ∧ K5Free G ∧ 0 < M ∧ totalW w = 12 * M ∧
  (∀ x, 0 < w x) ∧
  (∀ X Y, Eligible G w X Y → 3 * sumW w X + sumW w Y < 12 * M)

/-- Common neighborhood of a finite list of vertices (as a boolean set). -/
noncomputable def commonListB {n : Nat} (G : Rel n) (ts : List (Fin n)) : BSet n :=
  fun u => ts.all (fun t => adjB G t u)

theorem mem_commonListB_iff {n : Nat} (G : Rel n) (ts : List (Fin n)) (u : Fin n) :
    commonListB G ts u = true ↔ ∀ t ∈ ts, G t u := by
  simp [commonListB, List.all_eq_true, adjB_iff]

/-- Set of vertices seeing at least one triangle inside a list of vertices. -/
noncomputable def seesTriB {n : Nat} (G : Rel n) (ts : List (Fin n)) : BSet n :=
  fun u =>
    ts.any fun a => ts.any fun b => ts.any fun c =>
      adjB G a b && adjB G a c && adjB G b c &&
      adjB G a u && adjB G b u && adjB G c u

theorem mem_seesTriB_iff {n : Nat} (G : Rel n) (ts : List (Fin n)) (u : Fin n) :
    seesTriB G ts u = true ↔
      ∃ a ∈ ts, ∃ b ∈ ts, ∃ c ∈ ts,
        G a b ∧ G a c ∧ G b c ∧ G a u ∧ G b u ∧ G c u := by
  simp only [seesTriB, List.any_eq_true, Bool.and_eq_true, adjB_iff]
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩⟩
    exact ⟨a, ha, b, hb, c, hc, h1, h2, h3, h4, h5, h6⟩
  · rintro ⟨a, ha, b, hb, c, hc, h1, h2, h3, h4, h5, h6⟩
    exact ⟨a, ha, b, hb, c, hc, ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩⟩

/-- Helper: weighted sum over `List.finRange n` of `w u * f u`. -/
def sumWF {n : Nat} (w : Fin n → Nat) (f : Fin n → Nat) : Nat :=
  ((List.finRange n).map (fun u => w u * f u)).sum

theorem sumWF_const {n : Nat} (w : Fin n → Nat) (c : Nat) :
    sumWF w (fun _ => c) = c * totalW w := by
  unfold sumWF totalW
  have aux : ∀ xs : List (Fin n),
      (xs.map (fun u => w u * c)).sum = c * (xs.map w).sum := by
    intro xs; induction xs with
    | nil => simp
    | cons a r ih => simp only [List.map_cons, List.sum_cons, Nat.mul_add]; rw [ih, Nat.mul_comm (w a) c]
  exact aux _

theorem sumWF_ind {n : Nat} (w : Fin n → Nat) (S : BSet n) :
    sumWF w (fun u => if S u then 1 else 0) = sumW w S := by
  unfold sumWF sumW
  congr 1; apply List.map_congr_left; intro u _
  cases h : S u <;> simp [h]

theorem sumWF_add {n : Nat} (w : Fin n → Nat) (f g : Fin n → Nat) :
    sumWF w (fun u => f u + g u) = sumWF w f + sumWF w g := by
  unfold sumWF
  have aux : ∀ xs : List (Fin n),
      (xs.map (fun u => w u * (f u + g u))).sum =
      (xs.map (fun u => w u * f u)).sum + (xs.map (fun u => w u * g u)).sum := by
    intro xs; induction xs with
    | nil => simp
    | cons a r ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 : w a * (f a + g a) = w a * f a + w a * g a := Nat.mul_add _ _ _
      rw [h1, ih]; omega
  exact aux _

theorem sumWF_mul {n : Nat} (w : Fin n → Nat) (c : Nat) (f : Fin n → Nat) :
    sumWF w (fun u => c * f u) = c * sumWF w f := by
  unfold sumWF
  have aux : ∀ xs : List (Fin n),
      (xs.map (fun u => w u * (c * f u))).sum = c * (xs.map (fun u => w u * f u)).sum := by
    intro xs; induction xs with
    | nil => simp
    | cons a r ih =>
      simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]
      have : w a * (c * f a) = c * (w a * f a) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (w a) c, Nat.mul_assoc]
      omega
  exact aux _

theorem sumWF_le {n : Nat} (w : Fin n → Nat) {f g : Fin n → Nat}
    (h : ∀ u, f u ≤ g u) : sumWF w f ≤ sumWF w g := by
  unfold sumWF
  have aux : ∀ xs : List (Fin n),
      (xs.map (fun u => w u * f u)).sum ≤ (xs.map (fun u => w u * g u)).sum := by
    intro xs; induction xs with
    | nil => simp
    | cons a r ih =>
      simp only [List.map_cons, List.sum_cons]
      have := Nat.mul_le_mul_left (w a) (h a); omega
  exact aux _

theorem sumWF_le_pos {n : Nat} (w : Fin n → Nat) {f g : Fin n → Nat}
    (h : ∀ u, 0 < w u → f u ≤ g u) : sumWF w f ≤ sumWF w g := by
  unfold sumWF
  have aux : ∀ xs : List (Fin n),
      (xs.map (fun u => w u * f u)).sum ≤ (xs.map (fun u => w u * g u)).sum := by
    intro xs; induction xs with
    | nil => simp
    | cons a r ih =>
      simp only [List.map_cons, List.sum_cons]
      by_cases hw : 0 < w a
      · have := Nat.mul_le_mul_left (w a) (h a hw); omega
      · have : w a = 0 := by omega
        simp [this]; exact ih
  exact aux _

theorem sumWF_congr {n : Nat} (w : Fin n → Nat) {f g : Fin n → Nat}
    (h : ∀ u, f u = g u) : sumWF w f = sumWF w g := by
  unfold sumWF; congr 1; apply List.map_congr_left; intro u _; rw [h u]

theorem sumWF_sum_list {α : Type} {n : Nat} (w : Fin n → Nat) (xs : List α)
    (f : α → Fin n → Nat) :
    sumWF w (fun u => (xs.map (fun x => f x u)).sum) =
    (xs.map (fun x => sumWF w (f x))).sum := by
  induction xs with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    have := sumWF_const w 0; simpa using this
  | cons a r ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [sumWF_add, ih]

private theorem sum_le_of_le {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    simp only [List.map_cons, List.sum_cons]
    have := h a List.mem_cons_self
    have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx)); omega

private theorem sum_lt_of_lt {α : Type} (xs : List α) (f g : α → Nat) {a0 : α}
    (hm : a0 ∈ xs) (hle : ∀ x ∈ xs, f x ≤ g x) (hlt : f a0 < g a0) :
    (xs.map f).sum < (xs.map g).sum := by
  induction xs with
  | nil => cases hm
  | cons a r ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hm with rfl | hr
    · have := sum_le_of_le r f g (fun x hx => hle x (List.mem_cons_of_mem _ hx)); omega
    · have := hle a List.mem_cons_self
      have := ih hr (fun x hx => hle x (List.mem_cons_of_mem _ hx)); omega

/-- Maximal `K_5`-free edge-addition extension on `Fin n`. -/
theorem exists_max_k5_ext {n : Nat} (G : Rel n) (hs : Simple G) (hk5 : K5Free G) :
    ∃ G' : Rel n, Simple G' ∧ K5Free G' ∧ (∀ u v, G u v → G' u v) ∧
      (∀ u v, u ≠ v → ¬ G' u v →
        ∃ a b c, G' a b ∧ G' a c ∧ G' b c ∧
          G' u a ∧ G' u b ∧ G' u c ∧ G' v a ∧ G' v b ∧ G' v c) := by
  let edgeCount (H : Rel n) : Nat :=
    ((List.finRange n).map (fun u =>
      ((List.finRange n).map (fun v => if adjB H u v then 1 else 0)).sum)).sum
  let P : Nat → Prop := fun m =>
    ∃ H : Rel n, Simple H ∧ K5Free H ∧ (∀ u v, G u v → H u v) ∧ edgeCount H = m
  have hex : ∃ m, P m := ⟨edgeCount G, G, hs, hk5, fun _ _ h => h, rfl⟩
  have hbd : ∀ m, P m → m ≤ n * n := by
    rintro m ⟨H, _, _, _, rfl⟩
    have hrow : ∀ u ∈ List.finRange n,
        ((List.finRange n).map (fun v => if adjB H u v then 1 else 0)).sum ≤ n := fun u _ => by
      have h1 := sum_le_of_le (List.finRange n) (fun v => if adjB H u v then 1 else 0) (fun _ => 1)
        (fun v _ => by cases adjB H u v <;> simp)
      have hc : ((List.finRange n).map (fun _ => (1 : Nat))).sum = n := by
        have aux : ∀ xs : List (Fin n), (xs.map (fun _ => (1 : Nat))).sum = xs.length := by
          intro xs; induction xs with | nil => simp | cons _ r ih => simp [ih]; omega
        rw [aux, List.length_finRange]
      omega
    have h2 := sum_le_of_le (List.finRange n) _ (fun _ => n) hrow
    have hc : ((List.finRange n).map (fun _ => n)).sum = n * n := by
      have aux : ∀ xs : List (Fin n), (xs.map (fun _ => n)).sum = xs.length * n := by
        intro xs; induction xs with | nil => simp | cons _ r ih => simp [ih, Nat.succ_mul]; omega
      rw [aux, List.length_finRange]
    change ((List.finRange n).map (fun u => ((List.finRange n).map (fun v => if adjB H u v then 1 else 0)).sum)).sum ≤ n * n
    omega
  obtain ⟨m, ⟨H, hHs, hHk5, hGH, hHm⟩, hmax⟩ := exists_max_nat P (n * n) hex hbd
  refine ⟨H, hHs, hHk5, hGH, fun u v hne hnot => ?_⟩
  apply Classical.byContradiction; intro hno
  let H' : Rel n := fun a b => H a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u)
  have hH's : Simple H' := ⟨fun a h => by
    rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hHs.1 a h
    · exact hne rfl
    · exact hne rfl,
    fun a b h => by
      rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl (hHs.2 _ _ h)
      · exact .inr (.inr ⟨rfl, rfl⟩)
      · exact .inr (.inl ⟨rfl, rfl⟩)⟩
  have hH'k5 : K5Free H' := by
    have hcl : CliqueFree H' 5 := fun f hf => by
      have hpair : ∀ i j : Fin 5, i ≠ j →
          H (f i) (f j) ∨ (f i = u ∧ f j = v) ∨ (f i = v ∧ f j = u) := hf
      have hinj : ∀ i j : Fin 5, f i = f j → i = j := fun i j hij =>
        Classical.byContradiction fun hne' => hH's.1 (f i) (hij ▸ hf i j hne')
      -- Either no pair uses {u,v}, or a unique pair {p,q} uses {u,v}
      by_cases hhit : ∃ i j : Fin 5, i ≠ j ∧ f i = u ∧ f j = v
      · obtain ⟨p, q, hpq, hfp, hfq⟩ := hhit
        let rest := (List.finRange 5).filter (fun i => decide (i ≠ p ∧ i ≠ q))
        have hlen : rest.length = 3 := fin5_filter_len p q hpq
        have hnd_rest : rest.Nodup := (List.nodup_finRange 5).filter _
        have hmem_rest : ∀ i, i ∈ rest → i ≠ p ∧ i ≠ q := fun i hi =>
          of_decide_eq_true (List.mem_filter.mp hi).2
        have hthree : ∃ i1 i2 i3 : Fin 5, i1 ∈ rest ∧ i2 ∈ rest ∧ i3 ∈ rest ∧
            i1 ≠ i2 ∧ i1 ≠ i3 ∧ i2 ≠ i3 := by
          cases hr : rest with
          | nil => simp [hr] at hlen
          | cons a t1 =>
            cases t1 with
            | nil => simp [hr] at hlen
            | cons b t2 =>
              cases t2 with
              | nil => simp [hr] at hlen
              | cons c t3 =>
                rw [hr] at hnd_rest
                simp only [List.nodup_cons, List.mem_cons] at hnd_rest
                refine ⟨a, b, c, by simp, by simp, by simp,
                  fun e => hnd_rest.1 (Or.inl e),
                  fun e => hnd_rest.1 (Or.inr (Or.inl e)),
                  fun e => hnd_rest.2.1 (Or.inl e)⟩
        obtain ⟨i1, i2, i3, hi1, hi2, hi3, hne12, hne13, hne23⟩ := hthree
        have hm1 := hmem_rest i1 hi1
        have hm2 := hmem_rest i2 hi2
        have hm3 := hmem_rest i3 hi3
        have hH_of : ∀ x y : Fin 5, x ≠ y → (x ≠ p ∧ x ≠ q) ∨ (y ≠ p ∧ y ≠ q) → H (f x) (f y) := by
          intro x y hxy hnotpq
          rcases hf x y hxy with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact h
          · rcases hnotpq with ⟨hxp, hxq⟩ | ⟨hyp, hyq⟩
            · exact False.elim (hxp (hinj x p (h1.trans hfp.symm)))
            · exact False.elim (hyq (hinj y q (h2.trans hfq.symm)))
          · rcases hnotpq with ⟨hxp, hxq⟩ | ⟨hyp, hyq⟩
            · exact False.elim (hxq (hinj x q (h1.trans hfq.symm)))
            · exact False.elim (hyp (hinj y p (h2.trans hfp.symm)))
        exact hno ⟨f i1, f i2, f i3,
          hH_of i1 i2 hne12 (Or.inl hm1),
          hH_of i1 i3 hne13 (Or.inl hm1),
          hH_of i2 i3 hne23 (Or.inl hm2),
          hfp ▸ hH_of p i1 hm1.1.symm (Or.inr hm1),
          hfp ▸ hH_of p i2 hm2.1.symm (Or.inr hm2),
          hfp ▸ hH_of p i3 hm3.1.symm (Or.inr hm3),
          hfq ▸ hH_of q i1 hm1.2.symm (Or.inr hm1),
          hfq ▸ hH_of q i2 hm2.2.symm (Or.inr hm2),
          hfq ▸ hH_of q i3 hm3.2.symm (Or.inr hm3)⟩
      · have hallH : ∀ i j : Fin 5, i ≠ j → H (f i) (f j) := fun i j hij => by
          rcases hpair i j hij with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact h
          · exact False.elim (hhit ⟨i, j, hij, h1, h2⟩)
          · exact False.elim (hhit ⟨j, i, hij.symm, h2, h1⟩)
        exact (K5Free_iff_CliqueFree5 hHs).mp hHk5 f hallH
    exact (K5Free_iff_CliqueFree5 hH's).mpr hcl
  have hgt : edgeCount H < edgeCount H' := by
    refine sum_lt_of_lt (List.finRange n) _ _ (List.mem_finRange u)
      (fun a _ => sum_le_of_le (List.finRange n) _ _ (fun b _ => by
        cases hH : adjB H a b
        · simp
        · simp [(adjB_iff H' a b).mpr (.inl ((adjB_iff H a b).mp hH))]))
      (sum_lt_of_lt (List.finRange n) _ _ (List.mem_finRange v)
        (fun b _ => by
          cases hH : adjB H u b
          · simp
          · simp [(adjB_iff H' u b).mpr (.inl ((adjB_iff H u b).mp hH))])
        (by
          have h1 : adjB H u v = false := (adjB_false_iff H u v).mpr hnot
          have h2 : adjB H' u v = true := (adjB_iff H' u v).mpr (.inr (.inl ⟨rfl, rfl⟩))
          simp [h1, h2]))
  have hle := hmax (edgeCount H') ⟨H', hH's, hH'k5, fun a b h => .inl (hGH a b h), rfl⟩
  omega

/-- Every vertex in `Hyp` misses weight `< 4*M`, i.e., has degree `> 8*M`. -/
theorem wdeg_gt {n : Nat} {G : Rel n} {w : Fin n → Nat} {M : Nat} (h : Hyp G w M) (u : Fin n) :
    8 * M < wdeg G w u := by
  rcases h with ⟨hs, _, _, htot, hpos, helig⟩
  have hE : Eligible G w (setCompl (nbrB G u)) (singletonB u) :=
    ⟨fun v _ => hpos v, fun v _ => hpos v,
      ⟨u, by simp [setCompl, nbrB, adjB_false_iff, hs.1 u]⟩,
      ⟨u, by simp [singletonB]⟩,
      fun x y hx hy hxy => by
        simp only [singletonB, decide_eq_true_eq] at hy; subst hy
        simp only [setCompl, nbrB, Bool.not_eq_true', adjB_false_iff] at hx
        exact hx (hs.2 _ _ hxy)⟩
  have hb := helig _ _ hE
  have hp := sumW_add_compl w (nbrB G u)
  have h1 := sumW_singleton w u
  have hw := hpos u
  unfold wdeg; omega

theorem miss_lt {n : Nat} {G : Rel n} {w : Fin n → Nat} {M : Nat} (h : Hyp G w M) (u : Fin n) :
    sumW w (setCompl (nbrB G u)) < 4 * M := by
  have hd := wdeg_gt h u
  have hp := sumW_add_compl w (nbrB G u)
  have ht := h.2.2.2.1
  unfold wdeg at hd; omega

theorem indep_lt {n : Nat} {G : Rel n} {w : Fin n → Nat} {M : Nat} (h : Hyp G w M)
    {I : BSet n} (hI : IsIndep G I) : sumW w I < 3 * M := by
  by_cases hne : NonemptyB I
  · have hE : Eligible G w I I :=
      ⟨fun v _ => h.2.2.2.2.1 v, fun v _ => h.2.2.2.2.1 v, hne, hne, hI⟩
    have hb := h.2.2.2.2.2 I I hE; omega
  · have h0 : sumW w I = 0 := (sumW_eq_zero_iff w I).mpr (fun v hv => False.elim (hne ⟨v, hv⟩))
    have := h.2.2.1; omega

theorem common_indep_of_tri {n : Nat} {G : Rel n} (hk5 : K5Free G)
    {a b c : Fin n} (hab : G a b) (hac : G a c) (hbc : G b c) :
    IsIndep G (commonListB G [a, b, c]) := by
  intro u v hu hv huv
  have hau := (mem_commonListB_iff G [a, b, c] u).mp hu
  have hav := (mem_commonListB_iff G [a, b, c] v).mp hv
  exact hk5 a b c u v hab hac
    (hau a (by simp)) (hav a (by simp)) hbc
    (hau b (by simp)) (hav b (by simp))
    (hau c (by simp)) (hav c (by simp)) huv

theorem common_tf_of_edge {n : Nat} {G : Rel n} (hk5 : K5Free G)
    {u v : Fin n} (huv : G u v) :
    TriangleFreeOn G (fun x => commonB G u v x = true) := by
  intro a b c ha hb hc hab hac hbc
  simp only [commonB, setInter, nbrB, Bool.and_eq_true, adjB_iff] at ha hb hc
  exact hk5 u v a b c huv ha.1 hb.1 hc.1 ha.2 hb.2 hc.2 hab hac hbc

/-- Equation (2): `4*M + |V \ (N(u) ∪ N(v))| < |C({u,v})|` for every edge `uv`. -/
theorem common_edge_lb {n : Nat} {G : Rel n} {w : Fin n → Nat} {M : Nat} (h : Hyp G w M)
    {u v : Fin n} (_huv : G u v) :
    4 * M + sumW w (setCompl (setUnion (nbrB G u) (nbrB G v))) < sumW w (commonB G u v) := by
  have hu := wdeg_gt h u
  have hv := wdeg_gt h v
  have hi := sumW_union_add_inter w (nbrB G u) (nbrB G v)
  have hc := sumW_add_compl w (setUnion (nbrB G u) (nbrB G v))
  have ht := h.2.2.2.1
  unfold wdeg commonB at *; omega

theorem common_miss_lt {n : Nat} {G : Rel n} {w : Fin n → Nat} {M : Nat} (h : Hyp G w M)
    (htf_bd : ∀ S : BSet n, TriangleFreeOn G (fun x => S x = true) → sumW w S < 6 * M)
    {u v : Fin n} (huv : G u v) :
    sumW w (setCompl (setUnion (nbrB G u) (nbrB G v))) < 2 * M := by
  have h1 := common_edge_lb h huv
  have h2 := htf_bd (commonB G u v) (common_tf_of_edge h.2.1 huv)
  omega

/-- Private set `P_i` of a 4-clique `v : Fin 4 -> Fin n`. -/
noncomputable def privB {n : Nat} (G : Rel n) (v : Fin 4 → Fin n) (i : Fin 4) : BSet n :=
  fun u => (!adjB G (v i) u) && (List.finRange 4).all (fun j => decide (j = i) || adjB G (v j) u)

theorem mem_privB_iff {n : Nat} (G : Rel n) (v : Fin 4 → Fin n) (i : Fin 4) (u : Fin n) :
    privB G v i u = true ↔ ¬ G (v i) u ∧ ∀ j : Fin 4, j ≠ i → G (v j) u := by
  simp only [privB, Bool.and_eq_true, Bool.not_eq_true', adjB_false_iff,
    List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, adjB_iff]
  constructor
  · rintro ⟨hn, hall⟩
    refine ⟨hn, fun j hj => ?_⟩
    rcases hall j (List.mem_finRange j) with h | h
    · exact False.elim (hj h)
    · exact h
  · rintro ⟨hn, hall⟩
    refine ⟨hn, fun j _ => ?_⟩
    by_cases hji : j = i
    · exact Or.inl hji
    · exact Or.inr (hall j hji)

/-- Support set `E_{ij}` of vertices missing exactly `v i` and `v j` (for `i ≠ j`). -/
noncomputable def edgeSupB {n : Nat} (G : Rel n) (v : Fin 4 → Fin n) (i j : Fin 4) : BSet n :=
  fun u => (!adjB G (v i) u) && (!adjB G (v j) u) &&
    (List.finRange 4).all (fun k => decide (k = i ∨ k = j) || adjB G (v k) u)

theorem mem_edgeSupB_iff {n : Nat} (G : Rel n) (v : Fin 4 → Fin n) (i j : Fin 4) (u : Fin n) :
    edgeSupB G v i j u = true ↔
      ¬ G (v i) u ∧ ¬ G (v j) u ∧ ∀ k : Fin 4, k ≠ i → k ≠ j → G (v k) u := by
  simp only [edgeSupB, Bool.and_eq_true, Bool.not_eq_true', adjB_false_iff,
    List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, adjB_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, hall⟩
    refine ⟨h1, h2, fun k hki hkj => ?_⟩
    rcases hall k (List.mem_finRange k) with (rfl | rfl) | h
    · exact False.elim (hki rfl)
    · exact False.elim (hkj rfl)
    · exact h
  · rintro ⟨h1, h2, hall⟩
    refine ⟨⟨h1, h2⟩, fun k _ => ?_⟩
    by_cases hki : k = i
    · exact Or.inl (Or.inl hki)
    · by_cases hkj : k = j
      · exact Or.inl (Or.inr hkj)
      · exact Or.inr (hall k hki hkj)

def IsK4 {n : Nat} (G : Rel n) (v : Fin 4 → Fin n) : Prop :=
  ∀ i j : Fin 4, i ≠ j → G (v i) (v j)

theorem self_mem_privB {n : Nat} {G : Rel n} (hs : Simple G) {v : Fin 4 → Fin n}
    (hk : IsK4 G v) (i : Fin 4) : privB G v i (v i) = true :=
  (mem_privB_iff G v i (v i)).mpr ⟨hs.1 (v i), fun j hj => hk j i hj⟩

theorem privB_indep {n : Nat} {G : Rel n} (hk5 : K5Free G) {v : Fin 4 → Fin n}
    (hk : IsK4 G v) (i : Fin 4) : IsIndep G (privB G v i) := by
  intro x y hx hy hxy
  have hmx := ((mem_privB_iff G v i x).mp hx).2
  have hmy := ((mem_privB_iff G v i y).mp hy).2
  let j1 : Fin 4 := if i = 0 then 1 else 0
  let j2 : Fin 4 := if i = 0 then 2 else if i = 1 then 2 else 1
  let j3 : Fin 4 := if i = 3 then 2 else 3
  have hd : j1 ≠ i ∧ j2 ≠ i ∧ j3 ≠ i ∧ j1 ≠ j2 ∧ j1 ≠ j3 ∧ j2 ≠ j3 := by
    rcases fin4_cov i with rfl | rfl | rfl | rfl <;> decide
  exact hk5 (v j1) (v j2) (v j3) x y
    (hk j1 j2 hd.2.2.2.1) (hk j1 j3 hd.2.2.2.2.1) (hmx j1 hd.1) (hmy j1 hd.1)
    (hk j2 j3 hd.2.2.2.2.2) (hmx j2 hd.2.1) (hmy j2 hd.2.1)
    (hmx j3 hd.2.2.1) (hmy j3 hd.2.2.1) hxy

theorem privB_disj {n : Nat} {G : Rel n} {v : Fin 4 → Fin n} {i j : Fin 4} (hij : i ≠ j) :
    ∀ u, ¬ (privB G v i u = true ∧ privB G v j u = true) := by
  intro u ⟨h1, h2⟩
  exact ((mem_privB_iff G v i u).mp h1).1 (((mem_privB_iff G v j u).mp h2).2 i hij)

/-- Equation (3): `8*M < sum_i |P_i|` and `2*M < |Q|`. -/
theorem sum_priv_gt {n : Nat} {G : Rel n} {w : Fin n → Nat} {M : Nat} (h : Hyp G w M)
    {v : Fin 4 → Fin n} (hk : IsK4 G v) :
    8 * M < sumW w (privB G v 0) + sumW w (privB G v 1) +
      sumW w (privB G v 2) + sumW w (privB G v 3) := by
  have hm_sum :
      sumWF w (fun u =>
        (if !adjB G (v 0) u then 1 else 0) + (if !adjB G (v 1) u then 1 else 0) +
        (if !adjB G (v 2) u then 1 else 0) + (if !adjB G (v 3) u then 1 else 0)) < 16 * M := by
    rw [sumWF_add, sumWF_add, sumWF_add]
    have h0 : sumWF w (fun u => if !adjB G (v 0) u then 1 else 0) < 4 * M := by
      rw [show (fun u => if !adjB G (v 0) u then 1 else 0) = (fun u => if setCompl (nbrB G (v 0)) u then 1 else 0) from rfl, sumWF_ind]
      exact miss_lt h (v 0)
    have h1 : sumWF w (fun u => if !adjB G (v 1) u then 1 else 0) < 4 * M := by
      rw [show (fun u => if !adjB G (v 1) u then 1 else 0) = (fun u => if setCompl (nbrB G (v 1)) u then 1 else 0) from rfl, sumWF_ind]
      exact miss_lt h (v 1)
    have h2 : sumWF w (fun u => if !adjB G (v 2) u then 1 else 0) < 4 * M := by
      rw [show (fun u => if !adjB G (v 2) u then 1 else 0) = (fun u => if setCompl (nbrB G (v 2)) u then 1 else 0) from rfl, sumWF_ind]
      exact miss_lt h (v 2)
    have h3 : sumWF w (fun u => if !adjB G (v 3) u then 1 else 0) < 4 * M := by
      rw [show (fun u => if !adjB G (v 3) u then 1 else 0) = (fun u => if setCompl (nbrB G (v 3)) u then 1 else 0) from rfl, sumWF_ind]
      exact miss_lt h (v 3)
    omega
  have hpt : ∀ u : Fin n,
      2 ≤ ((if !adjB G (v 0) u then 1 else 0) + (if !adjB G (v 1) u then 1 else 0) +
           (if !adjB G (v 2) u then 1 else 0) + (if !adjB G (v 3) u then 1 else 0)) +
          ((if privB G v 0 u then 1 else 0) + (if privB G v 1 u then 1 else 0) +
           (if privB G v 2 u then 1 else 0) + (if privB G v 3 u then 1 else 0)) := by
    intro u
    let b0 := adjB G (v 0) u; let b1 := adjB G (v 1) u
    let b2 := adjB G (v 2) u; let b3 := adjB G (v 3) u
    let mc := (if !b0 then 1 else 0) + (if !b1 then 1 else 0) +
              (if !b2 then 1 else 0) + (if !b3 then 1 else 0)
    change 2 ≤ mc + _
    by_cases h2 : 2 ≤ mc
    · omega
    · by_cases h0 : mc = 0
      · exfalso
        have a0 : b0 = true := by cases hh : b0 <;> simp [mc, hh] at h0 ⊢
        have a1 : b1 = true := by cases hh : b1 <;> simp [mc, hh] at h0 ⊢
        have a2 : b2 = true := by cases hh : b2 <;> simp [mc, hh] at h0 ⊢
        have a3 : b3 = true := by cases hh : b3 <;> simp [mc, hh] at h0 ⊢
        exact h.2.1 (v 0) (v 1) (v 2) (v 3) u
          (hk 0 1 (by decide)) (hk 0 2 (by decide)) (hk 0 3 (by decide)) ((adjB_iff G _ _).mp a0)
          (hk 1 2 (by decide)) (hk 1 3 (by decide)) ((adjB_iff G _ _).mp a1)
          (hk 2 3 (by decide)) ((adjB_iff G _ _).mp a2) ((adjB_iff G _ _).mp a3)
      · have h1 : mc = 1 := by omega
        cases a0 : b0 <;> cases a1 : b1 <;> cases a2 : b2 <;> cases a3 : b3 <;>
          simp [mc, a0, a1, a2, a3] at h1
        · have hp : privB G v 0 u = true := (mem_privB_iff G v 0 u).mpr
            ⟨(adjB_false_iff G _ _).mp a0, fun j hj => by
              rcases fin4_cov j with rfl | rfl | rfl | rfl
              · exact absurd rfl hj
              · exact (adjB_iff G _ _).mp a1
              · exact (adjB_iff G _ _).mp a2
              · exact (adjB_iff G _ _).mp a3⟩
          simp [mc, a0, a1, a2, a3, hp]; omega
        · have hp : privB G v 1 u = true := (mem_privB_iff G v 1 u).mpr
            ⟨(adjB_false_iff G _ _).mp a1, fun j hj => by
              rcases fin4_cov j with rfl | rfl | rfl | rfl
              · exact (adjB_iff G _ _).mp a0
              · exact absurd rfl hj
              · exact (adjB_iff G _ _).mp a2
              · exact (adjB_iff G _ _).mp a3⟩
          simp [mc, a0, a1, a2, a3, hp]; omega
        · have hp : privB G v 2 u = true := (mem_privB_iff G v 2 u).mpr
            ⟨(adjB_false_iff G _ _).mp a2, fun j hj => by
              rcases fin4_cov j with rfl | rfl | rfl | rfl
              · exact (adjB_iff G _ _).mp a0
              · exact (adjB_iff G _ _).mp a1
              · exact absurd rfl hj
              · exact (adjB_iff G _ _).mp a3⟩
          simp [mc, a0, a1, a2, a3, hp]; omega
        · have hp : privB G v 3 u = true := (mem_privB_iff G v 3 u).mpr
            ⟨(adjB_false_iff G _ _).mp a3, fun j hj => by
              rcases fin4_cov j with rfl | rfl | rfl | rfl
              · exact (adjB_iff G _ _).mp a0
              · exact (adjB_iff G _ _).mp a1
              · exact (adjB_iff G _ _).mp a2
              · exact absurd rfl hj⟩
          simp [mc, a0, a1, a2, a3, hp]; omega
  have hsum := sumWF_le w hpt
  rw [sumWF_const, h.2.2.2.1, sumWF_add, sumWF_add, sumWF_add, sumWF_add, sumWF_add, sumWF_add, sumWF_add] at hsum
  simp only [sumWF_ind] at hsum
  have hm0 := miss_lt h (v 0); have hm1 := miss_lt h (v 1)
  have hm2 := miss_lt h (v 2); have hm3 := miss_lt h (v 3)
  change _ < 4 * M at hm0 hm1 hm2 hm3
  have he0 : sumW w (fun u => !adjB G (v 0) u) = sumW w (setCompl (nbrB G (v 0))) := rfl
  have he1 : sumW w (fun u => !adjB G (v 1) u) = sumW w (setCompl (nbrB G (v 1))) := rfl
  have he2 : sumW w (fun u => !adjB G (v 2) u) = sumW w (setCompl (nbrB G (v 2))) := rfl
  have he3 : sumW w (fun u => !adjB G (v 3) u) = sumW w (setCompl (nbrB G (v 3))) := rfl
  rw [he0, he1, he2, he3] at hsum; omega

theorem exists_exterior_k4 {n : Nat} {G : Rel n} {w : Fin n → Nat} {M : Nat} (h : Hyp G w M)
    (hk4_bd : ∀ S : BSet n, K4FreeOn G (fun x => S x = true) → sumW w S < 9 * M)
    {Q : BSet n} (hQind : IsIndep G Q) :
    ∃ v : Fin 4 → Fin n, (∀ i, Q (v i) = false) ∧ IsK4 G v := by
  have ha := indep_lt h hQind
  have hp := sumW_add_compl w Q
  have ht := h.2.2.2.1
  have hnot : ¬ K4FreeOn G (fun x => setCompl Q x = true) := fun hk4 => by
    have := hk4_bd (setCompl Q) hk4; omega
  unfold K4FreeOn at hnot
  have hex : ∃ a b c d, setCompl Q a = true ∧ setCompl Q b = true ∧ setCompl Q c = true ∧ setCompl Q d = true ∧
      G a b ∧ G a c ∧ G a d ∧ G b c ∧ G b d ∧ G c d := by
    apply Classical.byContradiction; intro hno
    exact hnot (fun a b c d ha hb hc hd h1 h2 h3 h4 h5 h6 => hno ⟨a, b, c, d, ha, hb, hc, hd, h1, h2, h3, h4, h5, h6⟩)
  obtain ⟨a, b, c, d, ha', hb', hc', hd', h1, h2, h3, h4, h5, h6⟩ := hex
  let v : Fin 4 → Fin n := fun i => match i.val with | 0 => a | 1 => b | 2 => c | _ => d
  refine ⟨v, fun i => ?_, fun i j hij => ?_⟩
  · rcases fin4_cov i with rfl | rfl | rfl | rfl
    · simpa [v, setCompl] using ha'
    · simpa [v, setCompl] using hb'
    · simpa [v, setCompl] using hc'
    · simpa [v, setCompl] using hd'
  · rcases fin4_cov i with rfl | rfl | rfl | rfl <;> rcases fin4_cov j with rfl | rfl | rfl | rfl
    · exact absurd rfl hij
    · exact h1
    · exact h2
    · exact h3
    · exact h.1.2 _ _ h1
    · exact absurd rfl hij
    · exact h4
    · exact h5
    · exact h.1.2 _ _ h2
    · exact h.1.2 _ _ h4
    · exact absurd rfl hij
    · exact h6
    · exact h.1.2 _ _ h3
    · exact h.1.2 _ _ h5
    · exact h.1.2 _ _ h6
    · exact absurd rfl hij

theorem max_indep_gt {n : Nat} {G : Rel n} {w : Fin n → Nat} {M : Nat} (h : Hyp G w M)
    (hk4_bd : ∀ S : BSet n, K4FreeOn G (fun x => S x = true) → sumW w S < 9 * M)
    {Q : BSet n} (hQind : IsIndep G Q)
    (hQmax : ∀ I : BSet n, (∀ x, I x = true → 0 < w x) → IsIndep G I → sumW w I ≤ sumW w Q) :
    2 * M < sumW w Q := by
  obtain ⟨v, _, hk⟩ := exists_exterior_k4 h hk4_bd hQind
  have hsp := sum_priv_gt h hk
  have hp0 := hQmax _ (fun x _ => h.2.2.2.2.1 x) (privB_indep h.2.1 hk 0)
  have hp1 := hQmax _ (fun x _ => h.2.2.2.2.1 x) (privB_indep h.2.1 hk 1)
  have hp2 := hQmax _ (fun x _ => h.2.2.2.2.1 x) (privB_indep h.2.1 hk 2)
  have hp3 := hQmax _ (fun x _ => h.2.2.2.2.1 x) (privB_indep h.2.1 hk 3)
  omega

/-- The set `U_{ij;k} = C({v_k, z_i, z_j}) ∩ (N(v_i) ∪ N(v_j))`. -/
noncomputable def Uset {n : Nat} (G : Rel n) (v z : Fin 4 → Fin n) (i j k : Fin 4) : BSet n :=
  fun u => adjB G (v k) u && adjB G (z i) u && adjB G (z j) u && (adjB G (v i) u || adjB G (v j) u)

theorem mem_Uset_iff {n : Nat} (G : Rel n) (v z : Fin 4 → Fin n) (i j k : Fin 4) (u : Fin n) :
    Uset G v z i j k u = true ↔
      G (v k) u ∧ G (z i) u ∧ G (z j) u ∧ (G (v i) u ∨ G (v j) u) := by
  simp [Uset, adjB_iff, and_assoc]

/-- Pointwise 7-cycle bound for Section 2.1 (checked over all `128` subsets of `Fin 7`). -/
private theorem anti7_bool_bound : ∀ (b0 b1 b2 b3 b4 b5 b6 : Bool),
    2 * ((if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) +
      (if b3 then 1 else 0) + (if b4 then 1 else 0) + (if b5 then 1 else 0) + (if b6 then 1 else 0)) +
    2 * (if (b0 && b3 && b5 && !b1 && !b2) then 1 else 0) ≤
      8 + 3 * (if (decide ((if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) +
        (if b3 then 1 else 0) + (if b4 then 1 else 0) + (if b5 then 1 else 0) + (if b6 then 1 else 0) ≥ 5) ||
        (b0 && b3 && b5) || (b1 && b4 && b6)) then 1 else 0) +
      (if (b0 && b1 && b2 && b3 && b4 && b5 && b6) then 1 else 0) +
      (if (b0 && b3 && b5) then 1 else 0) + (if (b1 && b4 && b6) then 1 else 0) := by
  decide

/-- Section 2.1: for three distinct bad indices `i, j, k`, `U_{ij;k}` is independent. -/
theorem Uset_indep {n : Nat} {G : Rel n} {w : Fin n → Nat} {M : Nat} (h : Hyp G w M)
    {Q : BSet n} (hQind : IsIndep G Q)
    (hQmax : ∀ I : BSet n, (∀ x, I x = true → 0 < w x) → IsIndep G I → sumW w I ≤ sumW w Q)
    {v z : Fin 4 → Fin n} (hk : IsK4 G v)
    {i j k l : Fin 4}
    (hd : i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l)
    (hziQ : Q (z i) = true) (hzjQ : Q (z j) = true) (hzkQ : Q (z k) = true)
    (hziP : privB G v i (z i) = true) (hzjP : privB G v j (z j) = true) (hzkP : privB G v k (z k) = true) :
    IsIndep G (Uset G v z i j k) := by
  intro x' y' hx' hy' hx'y'
  have hx := (mem_Uset_iff G v z i j k x').mp hx'
  have hy := (mem_Uset_iff G v z i j k y').mp hy'
  have hzi := (mem_privB_iff G v i (z i)).mp hziP
  have hzj := (mem_privB_iff G v j (z j)).mp hzjP
  have hzk := (mem_privB_iff G v k (z k)).mp hzkP
  -- First, neither {v_i, v_k, z_j} nor {v_j, v_k, z_i} can see both x' and y'
  have hno_i : ¬ (G (v i) x' ∧ G (v i) y') := fun ⟨h1, h2⟩ =>
    common_indep_of_tri h.2.1 (hk i k hd.2.1) (hzj.2 i hd.1) (hzj.2 k hd.2.2.2.1.symm)
      x' y'
      ((mem_commonListB_iff G _ _).mpr (by intro t ht; simp at ht; rcases ht with rfl | rfl | rfl; exact h1; exact hx.1; exact hx.2.2.1))
      ((mem_commonListB_iff G _ _).mpr (by intro t ht; simp at ht; rcases ht with rfl | rfl | rfl; exact h2; exact hy.1; exact hy.2.2.1))
      hx'y'
  have hno_j : ¬ (G (v j) x' ∧ G (v j) y') := fun ⟨h1, h2⟩ =>
    common_indep_of_tri h.2.1 (hk j k hd.2.2.2.1) (hzi.2 j hd.1.symm) (hzi.2 k hd.2.1.symm)
      x' y'
      ((mem_commonListB_iff G _ _).mpr (by intro t ht; simp at ht; rcases ht with rfl | rfl | rfl; exact h1; exact hx.1; exact hx.2.1))
      ((mem_commonListB_iff G _ _).mpr (by intro t ht; simp at ht; rcases ht with rfl | rfl | rfl; exact h2; exact hy.1; exact hy.2.1))
      hx'y'
  -- Relabel so x sees v_j (misses v_i) and y sees v_i (misses v_j)
  have hswap : ∃ x y : Fin n,
      G x y ∧ G (v k) x ∧ G (z i) x ∧ G (z j) x ∧ G (v j) x ∧ ¬ G (v i) x ∧
      G (v k) y ∧ G (z i) y ∧ G (z j) y ∧ G (v i) y ∧ ¬ G (v j) y := by
    rcases hx.2.2.2 with hxi | hxj <;> rcases hy.2.2.2 with hyi | hyj
    · exact False.elim (hno_i ⟨hxi, hyi⟩)
    · exact ⟨y', x', h.1.2 _ _ hx'y', hy.1, hy.2.1, hy.2.2.1, hyj, fun h' => hno_i ⟨hxi, h'⟩,
        hx.1, hx.2.1, hx.2.2.1, hxi, fun h' => hno_j ⟨h', hyj⟩⟩
    · exact ⟨x', y', hx'y', hx.1, hx.2.1, hx.2.2.1, hxj, fun h' => hno_i ⟨h', hyi⟩,
        hy.1, hy.2.1, hy.2.2.1, hyi, fun h' => hno_j ⟨hxj, h'⟩⟩
    · exact False.elim (hno_j ⟨hxj, hyj⟩)
  obtain ⟨x, y, hxy, hkx, hzix, hzjx, hvjx, hnvix, hky, hziy, hzjy, hviy, hnvjy⟩ := hswap
  have hvlx : ¬ G (v l) x := fun hvlx =>
    common_indep_of_tri h.2.1 (hk j k hd.2.2.2.1) (hzi.2 j hd.1.symm) (hzi.2 k hd.2.1.symm)
      x (v l)
      ((mem_commonListB_iff G _ _).mpr (by intro t ht; simp at ht; rcases ht with rfl | rfl | rfl; exact hvjx; exact hkx; exact hzix))
      ((mem_commonListB_iff G _ _).mpr (by intro t ht; simp at ht; rcases ht with rfl | rfl | rfl; exact hk j l hd.2.2.2.2.1; exact hk k l hd.2.2.2.2.2; exact h.1.2 _ _ (hzi.2 l hd.2.2.1.symm)))
      (h.1.2 _ _ hvlx)
  have hvly : ¬ G (v l) y := fun hvly =>
    common_indep_of_tri h.2.1 (hk i k hd.2.1) (hzj.2 i hd.1) (hzj.2 k hd.2.2.2.1.symm)
      y (v l)
      ((mem_commonListB_iff G _ _).mpr (by intro t ht; simp at ht; rcases ht with rfl | rfl | rfl; exact hviy; exact hky; exact hzjy))
      ((mem_commonListB_iff G _ _).mpr (by intro t ht; simp at ht; rcases ht with rfl | rfl | rfl; exact hk i l hd.2.2.1; exact hk k l hd.2.2.2.2.2; exact h.1.2 _ _ (hzj.2 l hd.2.2.2.2.1.symm)))
      (h.1.2 _ _ hvly)
  -- Order A = [v_i, z_i, z_j, v_j, y, v_l, x] (indices 0..6)
  let a0 := v i; let a1 := z i; let a2 := z j; let a3 := v j; let a4 := y; let a5 := v l; let a6 := x
  let A : List (Fin n) := [a0, a1, a2, a3, a4, a5, a6]
  let T1 : BSet n := commonListB G [a0, a3, a5]
  let T2 : BSet n := commonListB G [a1, a4, a6]
  let Y : BSet n := commonListB G A
  let X : BSet n := seesTriB G A
  let L : BSet n := setInter Q T1
  -- All 7 triangles of anti-C7 are actual triangles in G
  have htri : ∀ p q r : Fin n,
      (p = a0 ∧ q = a2 ∧ r = a4) ∨ (p = a0 ∧ q = a2 ∧ r = a5) ∨
      (p = a0 ∧ q = a3 ∧ r = a5) ∨ (p = a1 ∧ q = a3 ∧ r = a5) ∨
      (p = a1 ∧ q = a3 ∧ r = a6) ∨ (p = a1 ∧ q = a4 ∧ r = a6) ∨
      (p = a2 ∧ q = a4 ∧ r = a6) →
      G p q ∧ G p r ∧ G q r := by
    rintro p q r (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact ⟨hzj.2 i hd.1, hviy, hzjy⟩
    · exact ⟨hzj.2 i hd.1, hk i l hd.2.2.1, h.1.2 _ _ (hzj.2 l hd.2.2.2.2.1.symm)⟩
    · exact ⟨hk i j hd.1, hk i l hd.2.2.1, hk j l hd.2.2.2.2.1⟩
    · exact ⟨h.1.2 _ _ (hzi.2 j hd.1.symm), h.1.2 _ _ (hzi.2 l hd.2.2.1.symm), hk j l hd.2.2.2.2.1⟩
    · exact ⟨h.1.2 _ _ (hzi.2 j hd.1.symm), hzix, hvjx⟩
    · exact ⟨hziy, hzix, h.1.2 _ _ hxy⟩
    · exact ⟨hzjy, hzjx, h.1.2 _ _ hxy⟩
  have hvK_all : ∀ t ∈ A, G (v k) t := by
    intro t ht; simp only [A, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hk k i hd.2.1.symm
    · exact hzi.2 k hd.2.1.symm
    · exact hzj.2 k hd.2.2.2.1.symm
    · exact hk k j hd.2.2.2.1.symm
    · exact hky
    · exact hk k l hd.2.2.2.2.2
    · exact hkx
  have hY_vk : Y (v k) = true := (mem_commonListB_iff G A (v k)).mpr (fun t ht => h.1.2 _ _ (hvK_all t ht))
  have hX_vk : X (v k) = true := (mem_seesTriB_iff G A (v k)).mpr (by
    have ht035 := htri a0 a3 a5 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
    exact ⟨a0, by simp [A], a3, by simp [A], a5, by simp [A],
      ht035.1, ht035.2.1, ht035.2.2,
      h.1.2 _ _ (hvK_all a0 (by simp [A])),
      h.1.2 _ _ (hvK_all a3 (by simp [A])),
      h.1.2 _ _ (hvK_all a5 (by simp [A]))⟩)
  have hXY_no : NoEdgeBetween G X Y := by
    intro u v' hu hv' huv'
    obtain ⟨p, _, q, _, r, _, hpq, hpr, hqr, hpu, hqu, hru⟩ := (mem_seesTriB_iff G A u).mp hu
    have hvp := (mem_commonListB_iff G A v').mp hv'
    exact h.2.1 p q r u v' hpq hpr hpu (hvp p (by assumption))
      hqr hqu (hvp q (by assumption)) hru (hvp r (by assumption)) huv'
  have hXY_bd : 3 * sumW w X + sumW w Y < 12 * M :=
    h.2.2.2.2.2 X Y ⟨fun u _ => h.2.2.2.2.1 u, fun u _ => h.2.2.2.2.1 u,
      ⟨v k, hX_vk⟩, ⟨v k, hY_vk⟩, hXY_no⟩
  have hT1_ind : IsIndep G T1 := by
    have ht := htri a0 a3 a5 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
    exact common_indep_of_tri h.2.1 ht.1 ht.2.1 ht.2.2
  have hT2_ind : IsIndep G T2 := by
    have ht := htri a1 a4 a6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))
    exact common_indep_of_tri h.2.1 ht.1 ht.2.1 ht.2.2
  have hT2_le : sumW w T2 ≤ sumW w Q := hQmax T2 (fun u _ => h.2.2.2.2.1 u) hT2_ind
  have hL_zk : L (z k) = true := by
    simp only [L, setInter, Bool.and_eq_true, hzkQ, true_and]
    exact (mem_commonListB_iff G [a0, a3, a5] (z k)).mpr (fun t ht => by
      simp at ht; rcases ht with rfl | rfl | rfl
      · exact hzk.2 i hd.2.1
      · exact hzk.2 j hd.2.2.2.1
      · exact hzk.2 l hd.2.2.2.2.2.symm)
  have hQL_bd : 3 * sumW w (setUnion Q T1) + sumW w L < 12 * M :=
    h.2.2.2.2.2 (setUnion Q T1) L ⟨fun u _ => h.2.2.2.2.1 u, fun u _ => h.2.2.2.2.1 u,
      ⟨z k, by simp [setUnion, hzkQ]⟩, ⟨z k, hL_zk⟩, fun u v' hu hv' huv' => by
        simp only [L, setInter, Bool.and_eq_true] at hv'
        simp only [setUnion, Bool.or_eq_true] at hu
        rcases hu with huQ | huT
        · exact hQind u v' huQ hv'.1 huv'
        · exact hT1_ind u v' huT hv'.2 huv'⟩
  have hQL_eq : sumW w (setUnion Q T1) + sumW w L = sumW w Q + sumW w T1 :=
    sumW_union_add_inter w Q T1
  -- Pointwise inequality on every vertex u
  have hpt : ∀ u : Fin n,
      2 * ((if adjB G a0 u then 1 else 0) + (if adjB G a1 u then 1 else 0) +
           (if adjB G a2 u then 1 else 0) + (if adjB G a3 u then 1 else 0) +
           (if adjB G a4 u then 1 else 0) + (if adjB G a5 u then 1 else 0) +
           (if adjB G a6 u then 1 else 0)) +
      2 * (if L u then 1 else 0) ≤
      8 + 3 * (if X u then 1 else 0) + (if Y u then 1 else 0) +
      (if T1 u then 1 else 0) + (if T2 u then 1 else 0) := by
    intro u
    let b0 := adjB G a0 u; let b1 := adjB G a1 u; let b2 := adjB G a2 u
    let b3 := adjB G a3 u; let b4 := adjB G a4 u; let b5 := adjB G a5 u; let b6 := adjB G a6 u
    have hbool := anti7_bool_bound b0 b1 b2 b3 b4 b5 b6
    have hX_imp : (if (decide ((if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) +
        (if b3 then 1 else 0) + (if b4 then 1 else 0) + (if b5 then 1 else 0) +
        (if b6 then 1 else 0) ≥ 5) || (b0 && b3 && b5) || (b1 && b4 && b6)) then 1 else 0) ≤ (if X u then 1 else 0) := by
      by_cases hge5 : (decide ((if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) +
          (if b3 then 1 else 0) + (if b4 then 1 else 0) + (if b5 then 1 else 0) +
          (if b6 then 1 else 0) ≥ 5) || (b0 && b3 && b5) || (b1 && b4 && b6)) = true
      · simp only [hge5, ↓reduceIte]
        have htri_exists : (b0 && b2 && b4) || (b0 && b2 && b5) || (b0 && b3 && b5) ||
            (b1 && b3 && b5) || (b1 && b3 && b6) || (b1 && b4 && b6) ||
            (b2 && b4 && b6) = true := by
          have aux : ∀ (c0 c1 c2 c3 c4 c5 c6 : Bool),
              (decide ((if c0 then 1 else 0) + (if c1 then 1 else 0) + (if c2 then 1 else 0) +
              (if c3 then 1 else 0) + (if c4 then 1 else 0) + (if c5 then 1 else 0) +
              (if c6 then 1 else 0) ≥ 5) || (c0 && c3 && c5) || (c1 && c4 && c6)) = true →
              (c0 && c2 && c4) || (c0 && c2 && c5) || (c0 && c3 && c5) ||
              (c1 && c3 && c5) || (c1 && c3 && c6) || (c1 && c4 && c6) ||
              (c2 && c4 && c6) = true := by decide
          exact aux b0 b1 b2 b3 b4 b5 b6 hge5
        have hXu : X u = true := (mem_seesTriB_iff G A u).mpr (by
          simp only [Bool.or_eq_true, Bool.and_eq_true, b0, b1, b2, b3, b4, b5, b6] at htri_exists
          have toG := fun (a : Fin n) (ha : adjB G a u = true) => (adjB_iff G a u).mp ha
          rcases htri_exists with (((((h0 | h1) | h2) | h3) | h4) | h5) | h6
          · have ht := htri a0 a2 a4 (Or.inl ⟨rfl, rfl, rfl⟩)
            exact ⟨a0, by simp [A], a2, by simp [A], a4, by simp [A], ht.1, ht.2.1, ht.2.2, toG _ h0.1.1, toG _ h0.1.2, toG _ h0.2⟩
          · have ht := htri a0 a2 a5 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
            exact ⟨a0, by simp [A], a2, by simp [A], a5, by simp [A], ht.1, ht.2.1, ht.2.2, toG _ h1.1.1, toG _ h1.1.2, toG _ h1.2⟩
          · have ht := htri a0 a3 a5 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
            exact ⟨a0, by simp [A], a3, by simp [A], a5, by simp [A], ht.1, ht.2.1, ht.2.2, toG _ h2.1.1, toG _ h2.1.2, toG _ h2.2⟩
          · have ht := htri a1 a3 a5 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
            exact ⟨a1, by simp [A], a3, by simp [A], a5, by simp [A], ht.1, ht.2.1, ht.2.2, toG _ h3.1.1, toG _ h3.1.2, toG _ h3.2⟩
          · have ht := htri a1 a3 a6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))
            exact ⟨a1, by simp [A], a3, by simp [A], a6, by simp [A], ht.1, ht.2.1, ht.2.2, toG _ h4.1.1, toG _ h4.1.2, toG _ h4.2⟩
          · have ht := htri a1 a4 a6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))
            exact ⟨a1, by simp [A], a4, by simp [A], a6, by simp [A], ht.1, ht.2.1, ht.2.2, toG _ h5.1.1, toG _ h5.1.2, toG _ h5.2⟩
          · have h6' := of_decide_eq_true h6
            have ht := htri a2 a4 a6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))))
            exact ⟨a2, by simp [A], a4, by simp [A], a6, by simp [A], ht.1, ht.2.1, ht.2.2, toG _ h6'.1.1, toG _ h6'.1.2, toG _ h6'.2⟩)
        simp [hXu]
      · simp only [hge5]; exact Nat.zero_le _
    have hY_eq : (b0 && b1 && b2 && b3 && b4 && b5 && b6) = Y u := by
      apply Bool.eq_iff_iff.mpr; simp [Y, commonListB, A, b0, b1, b2, b3, b4, b5, b6, List.all_cons, List.all_nil, Bool.and_eq_true, and_assoc]
    have hT1_eq : (b0 && b3 && b5) = T1 u := by
      apply Bool.eq_iff_iff.mpr; simp [T1, commonListB, b0, b3, b5, List.all_cons, List.all_nil, Bool.and_eq_true, and_assoc]
    have hT2_eq : (b1 && b4 && b6) = T2 u := by
      apply Bool.eq_iff_iff.mpr; simp [T2, commonListB, b1, b4, b6, List.all_cons, List.all_nil, Bool.and_eq_true, and_assoc]
    have hL_imp : (if L u then 1 else 0) ≤ (if (b0 && b3 && b5 && !b1 && !b2) then 1 else 0) := by
      cases hLu : L u
      · simp
      · simp only [L, setInter, Bool.and_eq_true] at hLu
        have hb1 : b1 = false := (adjB_false_iff G a1 u).mpr (hQind (z i) u hziQ hLu.1)
        have hb2 : b2 = false := (adjB_false_iff G a2 u).mpr (hQind (z j) u hzjQ hLu.1)
        have ht1 : (b0 && b3 && b5) = true := hT1_eq.symm ▸ hLu.2
        simp [ht1, hb1, hb2]
    have hY_eq' : (if (b0 && b1 && b2 && b3 && b4 && b5 && b6) = true then 1 else 0) = (if Y u = true then 1 else 0) := by rw [hY_eq]
    have hT1_eq' : (if (b0 && b3 && b5) = true then 1 else 0) = (if T1 u = true then 1 else 0) := by rw [hT1_eq]
    have hT2_eq' : (if (b1 && b4 && b6) = true then 1 else 0) = (if T2 u = true then 1 else 0) := by rw [hT2_eq]
    rw [hY_eq', hT1_eq', hT2_eq'] at hbool
    have hL_le : (if L u = true then 1 else 0) ≤ (if (b0 && b3 && b5 && !b1 && !b2) = true then 1 else 0) := hL_imp
    have hX_le : (if (decide ((if b0 = true then 1 else 0) + (if b1 = true then 1 else 0) + (if b2 = true then 1 else 0) + (if b3 = true then 1 else 0) + (if b4 = true then 1 else 0) + (if b5 = true then 1 else 0) + (if b6 = true then 1 else 0) ≥ 5) || (b0 && b3 && b5) || (b1 && b4 && b6)) = true then 1 else 0) ≤ (if X u = true then 1 else 0) := hX_imp
    change 2 * ((if b0 = true then 1 else 0) + (if b1 = true then 1 else 0) + (if b2 = true then 1 else 0) + (if b3 = true then 1 else 0) + (if b4 = true then 1 else 0) + (if b5 = true then 1 else 0) + (if b6 = true then 1 else 0)) + 2 * (if L u = true then 1 else 0) ≤ 8 + 3 * (if X u = true then 1 else 0) + (if Y u = true then 1 else 0) + (if T1 u = true then 1 else 0) + (if T2 u = true then 1 else 0)
    omega
  have hsum := sumWF_le w hpt
  have hd_sum : 56 * M <
      wdeg G w a0 + wdeg G w a1 + wdeg G w a2 + wdeg G w a3 +
      wdeg G w a4 + wdeg G w a5 + wdeg G w a6 := by
    have := wdeg_gt h a0; have := wdeg_gt h a1; have := wdeg_gt h a2
    have := wdeg_gt h a3; have := wdeg_gt h a4; have := wdeg_gt h a5; have := wdeg_gt h a6
    omega
  have hLHS :
      sumWF w (fun u =>
        2 * ((if adjB G a0 u then 1 else 0) + (if adjB G a1 u then 1 else 0) +
             (if adjB G a2 u then 1 else 0) + (if adjB G a3 u then 1 else 0) +
             (if adjB G a4 u then 1 else 0) + (if adjB G a5 u then 1 else 0) +
             (if adjB G a6 u then 1 else 0)) + 2 * (if L u then 1 else 0)) =
      2 * (wdeg G w a0 + wdeg G w a1 + wdeg G w a2 + wdeg G w a3 +
           wdeg G w a4 + wdeg G w a5 + wdeg G w a6) + 2 * sumW w L := by
    rw [sumWF_add, sumWF_mul, sumWF_mul, sumWF_ind]
    rw [sumWF_add, sumWF_add, sumWF_add, sumWF_add, sumWF_add, sumWF_add]
    simp only [sumWF_ind]; rfl
  have hRHS :
      sumWF w (fun u =>
        8 + 3 * (if X u then 1 else 0) + (if Y u then 1 else 0) +
        (if T1 u then 1 else 0) + (if T2 u then 1 else 0)) =
      96 * M + 3 * sumW w X + sumW w Y + sumW w T1 + sumW w T2 := by
    rw [sumWF_add, sumWF_add, sumWF_add, sumWF_add, sumWF_const, h.2.2.2.1,
      sumWF_mul, sumWF_ind, sumWF_ind, sumWF_ind, sumWF_ind]; omega
  rw [hLHS, hRHS] at hsum
  omega

/-- Number of indices in `Fin 4` where `Q ∩ P_i` is nonempty (bad indices). -/
noncomputable def badB {n : Nat} (G : Rel n) (Q : BSet n) (v : Fin 4 → Fin n) (i : Fin 4) : Bool :=
  (List.finRange n).any (fun u => Q u && privB G v i u)

theorem mem_badB_iff {n : Nat} (G : Rel n) (Q : BSet n) (v : Fin 4 → Fin n) (i : Fin 4) :
    badB G Q v i = true ↔ ∃ z, Q z = true ∧ privB G v i z = true := by
  simp only [badB, List.any_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨z, _, h1, h2⟩; exact ⟨z, h1, h2⟩
  · rintro ⟨z, h1, h2⟩; exact ⟨z, List.mem_finRange z, h1, h2⟩

theorem not_badB_iff {n : Nat} (G : Rel n) (Q : BSet n) (v : Fin 4 → Fin n) (i : Fin 4) :
    badB G Q v i = false ↔ ∀ z, Q z = true → privB G v i z = false := by
  constructor
  · intro hf z hQz
    cases hp : privB G v i z
    · rfl
    · have : badB G Q v i = true := (mem_badB_iff G Q v i).mpr ⟨z, hQz, hp⟩
      rw [hf] at this; cases this
  · intro hall
    cases hb : badB G Q v i
    · rfl
    · obtain ⟨z, hQz, hp⟩ := (mem_badB_iff G Q v i).mp hb
      rw [hall z hQz] at hp; cases hp

noncomputable def badCount {n : Nat} (G : Rel n) (Q : BSet n) (v : Fin 4 → Fin n) : Nat :=
  (if badB G Q v 0 then 1 else 0) + (if badB G Q v 1 then 1 else 0) +
  (if badB G Q v 2 then 1 else 0) + (if badB G Q v 3 then 1 else 0)

/-- Section 2.2 (part 1): no exterior 4-clique has 3 bad indices. -/
theorem not_three_bad {n : Nat} {G : Rel n} {w : Fin n → Nat} {M : Nat} (h : Hyp G w M)
    {Q : BSet n} (hQind : IsIndep G Q)
    (hQmax : ∀ I : BSet n, (∀ x, I x = true → 0 < w x) → IsIndep G I → sumW w I ≤ sumW w Q)
    {v : Fin 4 → Fin n} (_hvQ : ∀ i, Q (v i) = false) (hk : IsK4 G v)
    {i j k l : Fin 4} (hd : i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l)
    (hbi : badB G Q v i = true) (hbj : badB G Q v j = true) (hbk : badB G Q v k = true)
    (hgl : badB G Q v l = false) : False := by
  obtain ⟨zi, hziQ, hziP⟩ := (mem_badB_iff G Q v i).mp hbi
  obtain ⟨zj, hzjQ, hzjP⟩ := (mem_badB_iff G Q v j).mp hbj
  obtain ⟨zk, hzkQ, hzkP⟩ := (mem_badB_iff G Q v k).mp hbk
  let z : Fin 4 → Fin n := fun r => if r = i then zi else if r = j then zj else zk
  have hzi_eq : z i = zi := by simp [z]
  have hzj_eq : z j = zj := by simp [z, hd.1.symm]
  have hzk_eq : z k = zk := by simp [z, hd.2.1.symm, hd.2.2.2.1.symm]
  have hU_ind : IsIndep G (Uset G v z i j k) :=
    Uset_indep h hQind hQmax hk hd (hzi_eq ▸ hziQ) (hzj_eq ▸ hzjQ) (hzk_eq ▸ hzkQ)
      (hzi_eq ▸ hziP) (hzj_eq ▸ hzjP) (hzk_eq ▸ hzkP)
  have hU_le := hQmax _ (fun x _ => h.2.2.2.2.1 x) hU_ind
  let C3 : BSet n := commonListB G [v i, v j, zk]
  have hzk_v := (mem_privB_iff G v k zk).mp hzkP
  have hC3_ind : IsIndep G C3 :=
    common_indep_of_tri h.2.1 (hk i j hd.1) (hzk_v.2 i hd.2.1) (hzk_v.2 j hd.2.2.2.1)
  have hC3_le := hQmax _ (fun x _ => h.2.2.2.2.1 x) hC3_ind
  have hpt : ∀ u : Fin n,
      (if adjB G (v i) u then 1 else 0) + (if adjB G (v j) u then 1 else 0) +
      (if adjB G (v k) u then 1 else 0) + (if adjB G zi u then 1 else 0) +
      (if adjB G zj u then 1 else 0) + (if adjB G zk u then 1 else 0) +
      2 * (if Q u then 1 else 0) ≤
      4 + (if Uset G v z i j k u then 1 else 0) + (if C3 u then 1 else 0) := by
    intro u
    cases hQu : Q u
    · let bi := adjB G (v i) u; let bj := adjB G (v j) u; let bk := adjB G (v k) u
      let b1 := adjB G zi u; let b2 := adjB G zj u; let b3 := adjB G zk u
      let cnt := (if bi then 1 else 0) + (if bj then 1 else 0) + (if bk then 1 else 0) +
                 (if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0)
      change cnt + 2 * 0 ≤ 4 + _ + _
      have hU_of : (bk && b1 && b2 && (bi || bj)) = true → Uset G v z i j k u = true := fun h' => by
        simp only [Bool.and_eq_true, Bool.or_eq_true, bi, bj, bk, b1, b2, adjB_iff] at h'
        exact (mem_Uset_iff G v z i j k u).mpr ⟨h'.1.1.1, hzi_eq ▸ h'.1.1.2, hzj_eq ▸ h'.1.2, h'.2⟩
      have hC_of : (bi && bj && b3) = true → C3 u = true := fun h' => by
        simp only [Bool.and_eq_true, bi, bj, b3, adjB_iff] at h'
        exact (mem_commonListB_iff G _ u).mpr (by
          intro t ht; simp at ht; rcases ht with rfl | rfl | rfl
          · exact h'.1.1
          · exact h'.1.2
          · exact h'.2)
      by_cases h4 : cnt ≤ 4
      · omega
      · by_cases h6 : cnt = 6
        · have c_all : bi = true ∧ bj = true ∧ bk = true ∧ b1 = true ∧ b2 = true ∧ b3 = true := by
            have aux : ∀ (c1 c2 c3 c4 c5 c6 : Bool),
                (if c1 then 1 else 0) + (if c2 then 1 else 0) + (if c3 then 1 else 0) +
                (if c4 then 1 else 0) + (if c5 then 1 else 0) + (if c6 then 1 else 0) = 6 →
                c1 = true ∧ c2 = true ∧ c3 = true ∧ c4 = true ∧ c5 = true ∧ c6 = true := by decide
            exact aux bi bj bk b1 b2 b3 h6
          have hu1 := hU_of (by simp [c_all.1, c_all.2.2.1, c_all.2.2.2.1, c_all.2.2.2.2.1])
          have hu2 := hC_of (by simp [c_all.1, c_all.2.1, c_all.2.2.2.2.2])
          rw [show (if Uset G v z i j k u = true then 1 else 0) = 1 from by simp [hu1],              show (if C3 u = true then 1 else 0) = 1 from by simp [hu2]]; omega
        · have hle6 : cnt ≤ 6 := by
            have b_le : ∀ x : Bool, (if x = true then 1 else 0) ≤ 1 := fun x => by cases x <;> decide
            have := b_le bi; have := b_le bj; have := b_le bk; have := b_le b1; have := b_le b2; have := b_le b3
            omega
          have h5 : cnt = 5 := by omega
          have hdisj : (bk && b1 && b2 && (bi || bj)) = true ∨ (bi && bj && b3) = true := by
            have aux : ∀ (c1 c2 c3 c4 c5 c6 : Bool),
                (if c1 then 1 else 0) + (if c2 then 1 else 0) + (if c3 then 1 else 0) +
                (if c4 then 1 else 0) + (if c5 then 1 else 0) + (if c6 then 1 else 0) = 5 →
                (c3 && c4 && c5 && (c1 || c2)) = true ∨ (c1 && c2 && c6) = true := by decide
            exact aux bi bj bk b1 b2 b3 h5
          rcases hdisj with h1' | h2'
          · have hu1 := hU_of h1'; rw [show (if Uset G v z i j k u = true then 1 else 0) = 1 from by simp [hu1]]; omega
          · have hu2 := hC_of h2'; rw [show (if C3 u = true then 1 else 0) = 1 from by simp [hu2]]; omega
    · have hz1 : adjB G zi u = false := (adjB_false_iff G _ _).mpr (hQind zi u hziQ hQu)
      have hz2 : adjB G zj u = false := (adjB_false_iff G _ _).mpr (hQind zj u hzjQ hQu)
      have hz3 : adjB G zk u = false := (adjB_false_iff G _ _).mpr (hQind zk u hzkQ hQu)
      have hnot3 : ¬ (G (v i) u ∧ G (v j) u ∧ G (v k) u) := fun ⟨a1, a2, a3⟩ => by
        have hcov : ∀ r : Fin 4, r = i ∨ r = j ∨ r = k ∨ r = l := fun r => by
          have aux : ∀ (x y z w t : Fin 4),
              (x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w) →
              (t = x ∨ t = y ∨ t = z ∨ t = w) := by decide
          exact aux i j k l r hd
        by_cases hvl : G (v l) u
        · have hall : ∀ r : Fin 4, G (v r) u := fun r => by
            rcases hcov r with rfl | rfl | rfl | rfl <;> assumption
          exact h.2.1 (v 0) (v 1) (v 2) (v 3) u
            (hk 0 1 (by decide)) (hk 0 2 (by decide)) (hk 0 3 (by decide)) (hall 0)
            (hk 1 2 (by decide)) (hk 1 3 (by decide)) (hall 1)
            (hk 2 3 (by decide)) (hall 2) (hall 3)
        · have hpl : privB G v l u = true := (mem_privB_iff G v l u).mpr ⟨hvl, fun r hr => by
            rcases hcov r with rfl | rfl | rfl | rfl
            · exact a1
            · exact a2
            · exact a3
            · exact absurd rfl hr⟩
          have hf := (not_badB_iff G Q v l).mp hgl u hQu
          rw [hf] at hpl; cases hpl
      cases hvi : adjB G (v i) u <;> cases hvj : adjB G (v j) u <;> cases hvk : adjB G (v k) u
      all_goals try (simp only [hz1, hz2, hz3, Bool.false_eq_true, ↓reduceIte]; omega)
      exact False.elim (hnot3 ⟨(adjB_iff G _ _).mp hvi, (adjB_iff G _ _).mp hvj, (adjB_iff G _ _).mp hvk⟩)
  have hsum := sumWF_le w hpt
  rw [sumWF_add, sumWF_add, sumWF_add, sumWF_add, sumWF_add, sumWF_add, sumWF_mul] at hsum
  rw [sumWF_add, sumWF_add, sumWF_const, h.2.2.2.1] at hsum
  simp only [sumWF_ind] at hsum
  change wdeg G w (v i) + wdeg G w (v j) + wdeg G w (v k) + wdeg G w zi + wdeg G w zj + wdeg G w zk + 2 * sumW w Q ≤ _ at hsum
  have := wdeg_gt h (v i); have := wdeg_gt h (v j); have := wdeg_gt h (v k)
  have := wdeg_gt h zi; have := wdeg_gt h zj; have := wdeg_gt h zk
  unfold wdeg at *
  omega

/-- Finite pointwise Farkas certificate for 4 bad indices (equation (4), 223 valid states). -/
private def fourBadFarkasCheck (v0 v1 v2 v3 z0 z1 z2 z3 q : Bool) : Bool :=
  let p0 := !v0 && v1 && v2 && v3
  let p1 := v0 && !v1 && v2 && v3
  let p2 := v0 && v1 && !v2 && v3
  let p3 := v0 && v1 && v2 && !v3
  let valid :=
    !(v0 && v1 && v2 && v3) &&
    (!q || (!z0 && !z1 && !z2 && !z3)) &&
    (!p0 || !z0) && (!p1 || !z1) && (!p2 || !z2) && (!p3 || !z3)
  let nv := (if v0 then 1 else 0) + (if v1 then 1 else 0) + (if v2 then 1 else 0) + (if v3 then 1 else 0)
  let nz := (if z0 then 1 else 0) + (if z1 then 1 else 0) + (if z2 then 1 else 0) + (if z3 then 1 else 0)
  let d0 := p0 && z1 && z2 && z3
  let d1 := p1 && z0 && z2 && z3
  let d2 := p2 && z0 && z1 && z3
  let d3 := p3 && z0 && z1 && z2
  let x0 := p0 || (!v0 && !v1 && v2 && v3 && z1) || (!v0 && v1 && !v2 && v3 && z2) || (!v0 && v1 && v2 && !v3 && z3)
  let x1 := p1 || (!v0 && !v1 && v2 && v3 && z0) || (v0 && !v1 && !v2 && v3 && z2) || (v0 && !v1 && v2 && !v3 && z3)
  let x2 := p2 || (!v0 && v1 && !v2 && v3 && z0) || (v0 && !v1 && !v2 && v3 && z1) || (v0 && v1 && !v2 && !v3 && z3)
  let x3 := p3 || (!v0 && v1 && v2 && !v3 && z0) || (v0 && !v1 && v2 && !v3 && z1) || (v0 && v1 && !v2 && !v3 && z2)
  let uSum :=
    (if (v2 && z0 && z1 && (v0 || v1)) then 1 else 0) +
    (if (v3 && z0 && z1 && (v0 || v1)) then 1 else 0) +
    (if (v1 && z0 && z2 && (v0 || v2)) then 1 else 0) +
    (if (v3 && z0 && z2 && (v0 || v2)) then 1 else 0) +
    (if (v1 && z0 && z3 && (v0 || v3)) then 1 else 0) +
    (if (v2 && z0 && z3 && (v0 || v3)) then 1 else 0) +
    (if (v0 && z1 && z2 && (v1 || v2)) then 1 else 0) +
    (if (v3 && z1 && z2 && (v1 || v2)) then 1 else 0) +
    (if (v0 && z1 && z3 && (v1 || v3)) then 1 else 0) +
    (if (v2 && z1 && z3 && (v1 || v3)) then 1 else 0) +
    (if (v0 && z2 && z3 && (v2 || v3)) then 1 else 0) +
    (if (v1 && z2 && z3 && (v2 || v3)) then 1 else 0)
  let nq := if q then 1 else 0
  let sumPQ := (if p0 && q then 1 else 0) + (if p1 && q then 1 else 0) + (if p2 && q then 1 else 0) + (if p3 && q then 1 else 0)
  let sumX := (if x0 then 1 else 0) + (if x1 then 1 else 0) + (if x2 then 1 else 0) + (if x3 then 1 else 0)
  let sumD := (if d0 then 1 else 0) + (if d1 then 1 else 0) + (if d2 then 1 else 0) + (if d3 then 1 else 0)
  !valid || decide (252 * nq + 360 * nq + 174 * nv + 87 * nz + 180 + 36 ≤
    42 + 464 + 232 + 45 * (3 * (if (p0 || q) then 1 else 0) + 3 * (if (p1 || q) then 1 else 0) +
      3 * (if (p2 || q) then 1 else 0) + 3 * (if (p3 || q) then 1 else 0) + sumPQ) +
    9 * (3 * sumX + sumD) + 30 * uSum)

private theorem four_bad_farkas_all :
    ∀ (v0 v1 v2 v3 z0 z1 z2 z3 q : Bool),
      fourBadFarkasCheck v0 v1 v2 v3 z0 z1 z2 z3 q = true := by
  decide

/-- Section 2.2 (part 2): no exterior 4-clique has 4 bad indices. -/
theorem not_four_bad {n : Nat} {G : Rel n} {w : Fin n → Nat} {M : Nat} (h : Hyp G w M)
    {Q : BSet n} (hQind : IsIndep G Q)
    (hQmax : ∀ I : BSet n, (∀ x, I x = true → 0 < w x) → IsIndep G I → sumW w I ≤ sumW w Q)
    {v : Fin 4 → Fin n} (hk : IsK4 G v)
    (hb : ∀ i : Fin 4, badB G Q v i = true) : False := by
  have hex : ∀ i : Fin 4, ∃ zi, Q zi = true ∧ privB G v i zi = true :=
    fun i => (mem_badB_iff G Q v i).mp (hb i)
  obtain ⟨z0, hz0Q, hz0P⟩ := hex 0
  obtain ⟨z1, hz1Q, hz1P⟩ := hex 1
  obtain ⟨z2, hz2Q, hz2P⟩ := hex 2
  obtain ⟨z3, hz3Q, hz3P⟩ := hex 3
  let z : Fin 4 → Fin n := fun i => match i.val with | 0 => z0 | 1 => z1 | 2 => z2 | _ => z3
  have hzQ : ∀ i : Fin 4, Q (z i) = true := fun i => by rcases fin4_cov i with rfl | rfl | rfl | rfl <;> assumption
  have hzP : ∀ i : Fin 4, privB G v i (z i) = true := fun i => by rcases fin4_cov i with rfl | rfl | rfl | rfl <;> assumption
  -- All 12 U_{ij;k} sets are independent
  have hU_le : ∀ i j k l : Fin 4,
      i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l →
      sumW w (Uset G v z i j k) ≤ sumW w Q := fun i j k l hd =>
    hQmax _ (fun x _ => h.2.2.2.2.1 x)
      (Uset_indep h hQind hQmax hk hd (hzQ i) (hzQ j) (hzQ k) (hzP i) (hzP j) (hzP k))
  -- Build D_i and X_i
  let D (i : Fin 4) : BSet n := fun u =>
    privB G v i u && (List.finRange 4).all (fun j => decide (j = i) || adjB G (z j) u)
  let X (i : Fin 4) : BSet n := fun u =>
    privB G v i u || (List.finRange 4).any (fun j => decide (j ≠ i) && edgeSupB G v i j u && adjB G (z j) u)
  have hDX_bd : ∀ i : Fin 4, 3 * sumW w (X i) + sumW w (D i) < 12 * M := fun i => by
    have hDvi : D i (v i) = true := by
      simp only [D, Bool.and_eq_true, self_mem_privB h.1 hk i, true_and, List.all_eq_true,
        Bool.or_eq_true, decide_eq_true_eq, adjB_iff]
      intro j _
      by_cases hji : j = i
      · exact Or.inl hji
      · exact Or.inr (h.1.2 _ _ (((mem_privB_iff G v j (z j)).mp (hzP j)).2 i (fun e => hji e.symm)))
    have hXvi : X i (v i) = true := by
      simp [X, self_mem_privB h.1 hk i]
    have hno : NoEdgeBetween G (X i) (D i) := by
      intro x y hx hy hxy
      simp only [D, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, adjB_iff] at hy
      simp only [X, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, adjB_iff] at hx
      rcases hx with hxp | ⟨j, _, ⟨hji, hEij⟩, hzjx⟩
      · exact privB_indep h.2.1 hk i x y hxp hy.1 hxy
      · have hzjy : G (z j) y := by
          rcases hy.2 j (List.mem_finRange j) with rfl | h'
          · exact absurd rfl hji
          · exact h'
        have hE := (mem_edgeSupB_iff G v i j x).mp hEij
        have hPy := (mem_privB_iff G v i y).mp hy.1
        have hzj_v := (mem_privB_iff G v j (z j)).mp (hzP j)
        -- Triangle: z_j and the two indices k1, k2 outside {i, j}
        let k1 : Fin 4 := match i.val, j.val with
          | 0, 1 | 1, 0 => 2 | 0, 2 | 2, 0 => 1 | 0, 3 | 3, 0 => 1
          | 1, 2 | 2, 1 => 0 | 1, 3 | 3, 1 => 0 | _, _ => 0
        let k2 : Fin 4 := match i.val, j.val with
          | 0, 1 | 1, 0 => 3 | 0, 2 | 2, 0 => 3 | 0, 3 | 3, 0 => 2
          | 1, 2 | 2, 1 => 3 | 1, 3 | 3, 1 => 2 | _, _ => 1
        have hd : k1 ≠ i ∧ k1 ≠ j ∧ k2 ≠ i ∧ k2 ≠ j ∧ k1 ≠ k2 := by
          rcases fin4_cov i with rfl | rfl | rfl | rfl <;> rcases fin4_cov j with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hji | decide
        exact h.2.1 (v k1) (v k2) (z j) x y
          (hk k1 k2 hd.2.2.2.2) (hzj_v.2 k1 hd.2.1)
          (hE.2.2 k1 hd.1 hd.2.1) (hPy.2 k1 hd.1)
          (hzj_v.2 k2 hd.2.2.2.1)
          (hE.2.2 k2 hd.2.2.1 hd.2.2.2.1) (hPy.2 k2 hd.2.2.1)
          hzjx hzjy hxy
    exact h.2.2.2.2.2 (X i) (D i) ⟨fun u _ => h.2.2.2.2.1 u, fun u _ => h.2.2.2.2.1 u,
      ⟨v i, hXvi⟩, ⟨v i, hDvi⟩, hno⟩
  have hPQ_bd : ∀ i : Fin 4, 3 * sumW w (setUnion (privB G v i) Q) + sumW w (setInter (privB G v i) Q) < 12 * M := fun i =>
    h.2.2.2.2.2 (setUnion (privB G v i) Q) (setInter (privB G v i) Q)
      ⟨fun u _ => h.2.2.2.2.1 u, fun u _ => h.2.2.2.2.1 u,
        ⟨z i, by simp [setUnion, hzQ i]⟩,
        ⟨z i, by simp [setInter, hzP i, hzQ i]⟩,
        fun x y hx hy hxy => by
          simp only [setInter, Bool.and_eq_true] at hy
          simp only [setUnion, Bool.or_eq_true] at hx
          rcases hx with hxp | hxq
          · exact privB_indep h.2.1 hk i x y hxp hy.1 hxy
          · exact hQind x y hxq hy.2 hxy⟩
  have hsum_priv := sum_priv_gt h hk
  have ha_gt : 2 * M < sumW w Q := by
    have := hQmax _ (fun x _ => h.2.2.2.2.1 x) (privB_indep h.2.1 hk 0)
    have := hQmax _ (fun x _ => h.2.2.2.2.1 x) (privB_indep h.2.1 hk 1)
    have := hQmax _ (fun x _ => h.2.2.2.2.1 x) (privB_indep h.2.1 hk 2)
    have := hQmax _ (fun x _ => h.2.2.2.2.1 x) (privB_indep h.2.1 hk 3)
    omega
  -- Pointwise Farkas inequality on every vertex u
  have hpt : ∀ u : Fin n,
      252 * (if Q u then 1 else 0) + 360 * (if Q u then 1 else 0) +
      174 * ((if adjB G (v 0) u then 1 else 0) + (if adjB G (v 1) u then 1 else 0) +
             (if adjB G (v 2) u then 1 else 0) + (if adjB G (v 3) u then 1 else 0)) +
      87 * ((if adjB G z0 u then 1 else 0) + (if adjB G z1 u then 1 else 0) +
            (if adjB G z2 u then 1 else 0) + (if adjB G z3 u then 1 else 0)) +
      180 + 36 ≤
      42 + 464 + 232 +
      45 * (3 * (if setUnion (privB G v 0) Q u then 1 else 0) +
            3 * (if setUnion (privB G v 1) Q u then 1 else 0) +
            3 * (if setUnion (privB G v 2) Q u then 1 else 0) +
            3 * (if setUnion (privB G v 3) Q u then 1 else 0) +
            ((if setInter (privB G v 0) Q u then 1 else 0) +
             (if setInter (privB G v 1) Q u then 1 else 0) +
             (if setInter (privB G v 2) Q u then 1 else 0) +
             (if setInter (privB G v 3) Q u then 1 else 0))) +
      9 * (3 * ((if X 0 u then 1 else 0) + (if X 1 u then 1 else 0) +
                (if X 2 u then 1 else 0) + (if X 3 u then 1 else 0)) +
           ((if D 0 u then 1 else 0) + (if D 1 u then 1 else 0) +
            (if D 2 u then 1 else 0) + (if D 3 u then 1 else 0))) +
      30 * ((if Uset G v z 0 1 2 u then 1 else 0) + (if Uset G v z 0 1 3 u then 1 else 0) +
            (if Uset G v z 0 2 1 u then 1 else 0) + (if Uset G v z 0 2 3 u then 1 else 0) +
            (if Uset G v z 0 3 1 u then 1 else 0) + (if Uset G v z 0 3 2 u then 1 else 0) +
            (if Uset G v z 1 2 0 u then 1 else 0) + (if Uset G v z 1 2 3 u then 1 else 0) +
            (if Uset G v z 1 3 0 u then 1 else 0) + (if Uset G v z 1 3 2 u then 1 else 0) +
            (if Uset G v z 2 3 0 u then 1 else 0) + (if Uset G v z 2 3 1 u then 1 else 0)) := by
    intro u
    let bv0 := adjB G (v 0) u; let bv1 := adjB G (v 1) u; let bv2 := adjB G (v 2) u; let bv3 := adjB G (v 3) u
    let bz0 := adjB G z0 u; let bz1 := adjB G z1 u; let bz2 := adjB G z2 u; let bz3 := adjB G z3 u
    let bq := Q u
    have hno4 : (bv0 && bv1 && bv2 && bv3) = false := by
      cases h0 : bv0 <;> cases h1 : bv1 <;> cases h2 : bv2 <;> cases h3 : bv3 <;> try rfl
      exact False.elim (h.2.1 (v 0) (v 1) (v 2) (v 3) u
        (hk 0 1 (by decide)) (hk 0 2 (by decide)) (hk 0 3 (by decide)) ((adjB_iff G _ _).mp h0)
        (hk 1 2 (by decide)) (hk 1 3 (by decide)) ((adjB_iff G _ _).mp h1)
        (hk 2 3 (by decide)) ((adjB_iff G _ _).mp h2) ((adjB_iff G _ _).mp h3))
    have hq_miss : (bq = false || (!bz0 && !bz1 && !bz2 && !bz3)) = true := by
      cases hqu : bq
      · simp
      · have m0 : bz0 = false := (adjB_false_iff G _ _).mpr (hQind z0 u hz0Q hqu)
        have m1 : bz1 = false := (adjB_false_iff G _ _).mpr (hQind z1 u hz1Q hqu)
        have m2 : bz2 = false := (adjB_false_iff G _ _).mpr (hQind z2 u hz2Q hqu)
        have m3 : bz3 = false := (adjB_false_iff G _ _).mpr (hQind z3 u hz3Q hqu)
        simp [m0, m1, m2, m3]
    have hpriv_eq : ∀ i : Fin 4, privB G v i u =
        match i.val with
        | 0 => !bv0 && bv1 && bv2 && bv3
        | 1 => bv0 && !bv1 && bv2 && bv3
        | 2 => bv0 && bv1 && !bv2 && bv3
        | _ => bv0 && bv1 && bv2 && !bv3 := fun i => by
      rcases fin4_cov i with rfl | rfl | rfl | rfl <;> apply Bool.eq_iff_iff.mpr <;>
        simp [mem_privB_iff, bv0, bv1, bv2, bv3, adjB_iff, adjB_false_iff, Bool.and_eq_true] <;>
        constructor <;> intro hh
      · exact ⟨⟨⟨hh.1, hh.2 1 (by decide)⟩, hh.2 2 (by decide)⟩, hh.2 3 (by decide)⟩
      · exact ⟨hh.1.1.1, fun j hj => by rcases fin4_cov j with rfl | rfl | rfl | rfl; exact absurd rfl hj; exact hh.1.1.2; exact hh.1.2; exact hh.2⟩
      · exact ⟨⟨⟨hh.2 0 (by decide), hh.1⟩, hh.2 2 (by decide)⟩, hh.2 3 (by decide)⟩
      · exact ⟨hh.1.1.2, fun j hj => by rcases fin4_cov j with rfl | rfl | rfl | rfl; exact hh.1.1.1; exact absurd rfl hj; exact hh.1.2; exact hh.2⟩
      · exact ⟨⟨⟨hh.2 0 (by decide), hh.2 1 (by decide)⟩, hh.1⟩, hh.2 3 (by decide)⟩
      · exact ⟨hh.1.2, fun j hj => by rcases fin4_cov j with rfl | rfl | rfl | rfl; exact hh.1.1.1; exact hh.1.1.2; exact absurd rfl hj; exact hh.2⟩
      · exact ⟨⟨⟨hh.2 0 (by decide), hh.2 1 (by decide)⟩, hh.2 2 (by decide)⟩, hh.1⟩
      · exact ⟨hh.2, fun j hj => by rcases fin4_cov j with rfl | rfl | rfl | rfl; exact hh.1.1.1; exact hh.1.1.2; exact hh.1.2; exact absurd rfl hj⟩
    have hpz : ∀ i : Fin 4, (privB G v i u = false || !adjB G (z i) u) = true := fun i => by
      cases hp : privB G v i u
      · simp
      · have : adjB G (z i) u = false := (adjB_false_iff G _ _).mpr (privB_indep h.2.1 hk i (z i) u (hzP i) hp)
        simp [this]
    have hD_eq : ∀ i : Fin 4, D i u =
        match i.val with
        | 0 => privB G v 0 u && bz1 && bz2 && bz3
        | 1 => privB G v 1 u && bz0 && bz2 && bz3
        | 2 => privB G v 2 u && bz0 && bz1 && bz3
        | _ => privB G v 3 u && bz0 && bz1 && bz2 := fun i => by
      have aux : ∀ (i0 j1 j2 j3 : Fin 4), j1 ≠ i0 → j2 ≠ i0 → j3 ≠ i0 →
          (∀ j : Fin 4, j = i0 ∨ j = j1 ∨ j = j2 ∨ j = j3) →
          D i0 u = (privB G v i0 u && adjB G (z j1) u && adjB G (z j2) u && adjB G (z j3) u) :=
        fun i0 j1 j2 j3 h1 h2 h3 hcov => by
          apply Bool.eq_iff_iff.mpr
          simp only [D, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
            List.mem_finRange, true_implies]
          constructor
          · rintro ⟨hp, hall⟩
            have hz_of : ∀ j : Fin 4, j ≠ i0 → adjB G (z j) u = true := fun j hj => by
              rcases hall j with rfl | h'
              · exact absurd rfl hj
              · exact h'
            exact ⟨⟨⟨hp, hz_of j1 h1⟩, hz_of j2 h2⟩, hz_of j3 h3⟩
          · rintro ⟨⟨⟨hp, ha1⟩, ha2⟩, ha3⟩
            exact ⟨hp, fun j => by
              rcases hcov j with rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr ha1
              · exact Or.inr ha2
              · exact Or.inr ha3⟩
      rcases fin4_cov i with rfl | rfl | rfl | rfl
      · exact aux 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
      · exact aux 1 0 2 3 (by decide) (by decide) (by decide) (by decide)
      · exact aux 2 0 1 3 (by decide) (by decide) (by decide) (by decide)
      · exact aux 3 0 1 2 (by decide) (by decide) (by decide) (by decide)
    have hE_eq : ∀ i j : Fin 4, i ≠ j → (edgeSupB G v i j u = true ↔
        match i.val, j.val with
        | 0, 1 | 1, 0 => bv0 = false ∧ bv1 = false ∧ bv2 = true ∧ bv3 = true
        | 0, 2 | 2, 0 => bv0 = false ∧ bv1 = true ∧ bv2 = false ∧ bv3 = true
        | 0, 3 | 3, 0 => bv0 = false ∧ bv1 = true ∧ bv2 = true ∧ bv3 = false
        | 1, 2 | 2, 1 => bv0 = true ∧ bv1 = false ∧ bv2 = false ∧ bv3 = true
        | 1, 3 | 3, 1 => bv0 = true ∧ bv1 = false ∧ bv2 = true ∧ bv3 = false
        | _, _ => bv0 = true ∧ bv1 = true ∧ bv2 = false ∧ bv3 = false) := by
      have pair_aux : ∀ (i j k1 k2 : Fin 4), i ≠ j →
          (∀ k : Fin 4, k ≠ i → k ≠ j → k = k1 ∨ k = k2) →
          k1 ≠ i → k1 ≠ j → k2 ≠ i → k2 ≠ j →
          (edgeSupB G v i j u = true ↔
            adjB G (v i) u = false ∧ adjB G (v j) u = false ∧
            adjB G (v k1) u = true ∧ adjB G (v k2) u = true) :=
        fun i j k1 k2 _ hcov hk1i hk1j hk2i hk2j => by
          rw [mem_edgeSupB_iff]
          simp only [adjB_iff, adjB_false_iff]
          constructor
          · rintro ⟨a1, a2, hall⟩
            exact ⟨a1, a2, hall k1 hk1i hk1j, hall k2 hk2i hk2j⟩
          · rintro ⟨a1, a2, b1, b2⟩
            refine ⟨a1, a2, fun k hki hkj => ?_⟩
            rcases hcov k hki hkj with rfl | rfl
            · exact b1
            · exact b2
      intro i j hij
      rcases fin4_cov i with rfl | rfl | rfl | rfl <;>
      rcases fin4_cov j with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hij | (
        show _ ↔ _
        first
        | exact (pair_aux 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ⟨fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩, fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩⟩
        | exact (pair_aux 1 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ⟨fun ⟨a,b,c,d⟩ => ⟨b,a,c,d⟩, fun ⟨a,b,c,d⟩ => ⟨b,a,c,d⟩⟩
        | exact (pair_aux 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ⟨fun ⟨a,b,c,d⟩ => ⟨a,c,b,d⟩, fun ⟨a,b,c,d⟩ => ⟨a,c,b,d⟩⟩
        | exact (pair_aux 2 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ⟨fun ⟨a,b,c,d⟩ => ⟨b,c,a,d⟩, fun ⟨a,b,c,d⟩ => ⟨c,a,b,d⟩⟩
        | exact (pair_aux 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ⟨fun ⟨a,b,c,d⟩ => ⟨a,c,d,b⟩, fun ⟨a,b,c,d⟩ => ⟨a,d,b,c⟩⟩
        | exact (pair_aux 3 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ⟨fun ⟨a,b,c,d⟩ => ⟨b,c,d,a⟩, fun ⟨a,b,c,d⟩ => ⟨d,a,b,c⟩⟩
        | exact (pair_aux 1 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ⟨fun ⟨a,b,c,d⟩ => ⟨c,a,b,d⟩, fun ⟨a,b,c,d⟩ => ⟨b,c,a,d⟩⟩
        | exact (pair_aux 2 1 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ⟨fun ⟨a,b,c,d⟩ => ⟨c,b,a,d⟩, fun ⟨a,b,c,d⟩ => ⟨c,b,a,d⟩⟩
        | exact (pair_aux 1 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ⟨fun ⟨a,b,c,d⟩ => ⟨c,a,d,b⟩, fun ⟨a,b,c,d⟩ => ⟨b,d,a,c⟩⟩
        | exact (pair_aux 3 1 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ⟨fun ⟨a,b,c,d⟩ => ⟨c,b,d,a⟩, fun ⟨a,b,c,d⟩ => ⟨d,b,a,c⟩⟩
        | exact (pair_aux 2 3 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ⟨fun ⟨a,b,c,d⟩ => ⟨c,d,a,b⟩, fun ⟨a,b,c,d⟩ => ⟨c,d,a,b⟩⟩
        | exact (pair_aux 3 2 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ⟨fun ⟨a,b,c,d⟩ => ⟨c,d,b,a⟩, fun ⟨a,b,c,d⟩ => ⟨d,c,a,b⟩⟩)
    have hX_eq : ∀ i : Fin 4, X i u =
        match i.val with
        | 0 => privB G v 0 u || (!bv0 && !bv1 && bv2 && bv3 && bz1) || (!bv0 && bv1 && !bv2 && bv3 && bz2) || (!bv0 && bv1 && bv2 && !bv3 && bz3)
        | 1 => privB G v 1 u || (!bv0 && !bv1 && bv2 && bv3 && bz0) || (bv0 && !bv1 && !bv2 && bv3 && bz2) || (bv0 && !bv1 && bv2 && !bv3 && bz3)
        | 2 => privB G v 2 u || (!bv0 && bv1 && !bv2 && bv3 && bz0) || (bv0 && !bv1 && !bv2 && bv3 && bz1) || (bv0 && bv1 && !bv2 && !bv3 && bz3)
        | _ => privB G v 3 u || (!bv0 && bv1 && bv2 && !bv3 && bz0) || (bv0 && !bv1 && bv2 && !bv3 && bz1) || (bv0 && bv1 && !bv2 && !bv3 && bz2) := fun i => by
      have aux : ∀ (i0 j1 j2 j3 : Fin 4), i0 ≠ j1 → i0 ≠ j2 → i0 ≠ j3 →
          (∀ j : Fin 4, j ≠ i0 → j = j1 ∨ j = j2 ∨ j = j3) →
          X i0 u = (privB G v i0 u || (edgeSupB G v i0 j1 u && adjB G (z j1) u) ||
            (edgeSupB G v i0 j2 u && adjB G (z j2) u) || (edgeSupB G v i0 j3 u && adjB G (z j3) u)) :=
        fun i0 j1 j2 j3 h1 h2 h3 hcov => by
          apply Bool.eq_iff_iff.mpr
          simp only [X, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
            List.mem_finRange, true_and]
          constructor
          · rintro (hp | ⟨j, ⟨hji, hE⟩, hzj⟩)
            · exact Or.inl (Or.inl (Or.inl hp))
            · rcases hcov j hji with rfl | rfl | rfl
              · exact Or.inl (Or.inl (Or.inr ⟨hE, hzj⟩))
              · exact Or.inl (Or.inr ⟨hE, hzj⟩)
              · exact Or.inr ⟨hE, hzj⟩
          · rintro (((hp | ⟨hE, hzj⟩) | ⟨hE, hzj⟩) | ⟨hE, hzj⟩)
            · exact Or.inl hp
            · exact Or.inr ⟨j1, ⟨h1.symm, hE⟩, hzj⟩
            · exact Or.inr ⟨j2, ⟨h2.symm, hE⟩, hzj⟩
            · exact Or.inr ⟨j3, ⟨h3.symm, hE⟩, hzj⟩
      have mkE : ∀ (p q : Fin 4), p ≠ q → ∀ (c0 c1 c2 c3 : Bool),
          (edgeSupB G v p q u = true ↔ bv0 = c0 ∧ bv1 = c1 ∧ bv2 = c2 ∧ bv3 = c3) →
          edgeSupB G v p q u = ((bv0 == c0) && (bv1 == c1) && (bv2 == c2) && (bv3 == c3)) :=
        fun p q _ c0 c1 c2 c3 hiff => by
          apply Bool.eq_iff_iff.mpr
          rw [hiff]
          have aux : ∀ (a0 a1 a2 a3 d0 d1 d2 d3 : Bool),
              (a0 = d0 ∧ a1 = d1 ∧ a2 = d2 ∧ a3 = d3) ↔
              ((a0 == d0) && (a1 == d1) && (a2 == d2) && (a3 == d3)) = true := by decide
          exact aux bv0 bv1 bv2 bv3 c0 c1 c2 c3
      have beq_t : ∀ b : Bool, (b == true) = b := fun b => by cases b <;> rfl
      have beq_f : ∀ b : Bool, (b == false) = !b := fun b => by cases b <;> rfl
      rcases fin4_cov i with rfl | rfl | rfl | rfl
      · rw [aux 0 1 2 3 (by decide) (by decide) (by decide) (by decide)]
        have h1 := mkE 0 1 (by decide) false false true true (hE_eq 0 1 (by decide))
        have h2 := mkE 0 2 (by decide) false true false true (hE_eq 0 2 (by decide))
        have h3 := mkE 0 3 (by decide) false true true false (hE_eq 0 3 (by decide))
        rw [h1, h2, h3]
        simp only [beq_t, beq_f]; rfl
      · rw [aux 1 0 2 3 (by decide) (by decide) (by decide) (by decide)]
        have h1 := mkE 1 0 (by decide) false false true true (hE_eq 1 0 (by decide))
        have h2 := mkE 1 2 (by decide) true false false true (hE_eq 1 2 (by decide))
        have h3 := mkE 1 3 (by decide) true false true false (hE_eq 1 3 (by decide))
        rw [h1, h2, h3]
        simp only [beq_t, beq_f]; rfl
      · rw [aux 2 0 1 3 (by decide) (by decide) (by decide) (by decide)]
        have h1 := mkE 2 0 (by decide) false true false true (hE_eq 2 0 (by decide))
        have h2 := mkE 2 1 (by decide) true false false true (hE_eq 2 1 (by decide))
        have h3 := mkE 2 3 (by decide) true true false false (hE_eq 2 3 (by decide))
        rw [h1, h2, h3]
        simp only [beq_t, beq_f]; rfl
      · rw [aux 3 0 1 2 (by decide) (by decide) (by decide) (by decide)]
        have h1 := mkE 3 0 (by decide) false true true false (hE_eq 3 0 (by decide))
        have h2 := mkE 3 1 (by decide) true false true false (hE_eq 3 1 (by decide))
        have h3 := mkE 3 2 (by decide) true true false false (hE_eq 3 2 (by decide))
        rw [h1, h2, h3]
        simp only [beq_t, beq_f]; rfl
    have hf := four_bad_farkas_all bv0 bv1 bv2 bv3 bz0 bz1 bz2 bz3 bq
    have hp0_z := hpz 0; have hp1_z := hpz 1; have hp2_z := hpz 2; have hp3_z := hpz 3
    simp only [hpriv_eq, z] at hp0_z hp1_z hp2_z hp3_z
    have hq_miss_f : (!bq || (!bz0 && !bz1 && !bz2 && !bz3)) = true := by
      cases hqb : bq
      · simp
      · simp [hqb] at hq_miss; simp [hq_miss]
    have hval :
        (!(bv0 && bv1 && bv2 && bv3) &&
         (!bq || (!bz0 && !bz1 && !bz2 && !bz3)) &&
         (!(!bv0 && bv1 && bv2 && bv3) || !bz0) &&
         (!(bv0 && !bv1 && bv2 && bv3) || !bz1) &&
         (!(bv0 && bv1 && !bv2 && bv3) || !bz2) &&
         (!(bv0 && bv1 && bv2 && !bv3) || !bz3)) = true := by
      have hp0' : (!(!bv0 && bv1 && bv2 && bv3) || !bz0) = true := by
        cases h0 : (!bv0 && bv1 && bv2 && bv3) <;> simp [h0] at hp0_z ⊢; exact hp0_z
      have hp1' : (!(bv0 && !bv1 && bv2 && bv3) || !bz1) = true := by
        cases h1 : (bv0 && !bv1 && bv2 && bv3) <;> simp [h1] at hp1_z ⊢; exact hp1_z
      have hp2' : (!(bv0 && bv1 && !bv2 && bv3) || !bz2) = true := by
        cases h2 : (bv0 && bv1 && !bv2 && bv3) <;> simp [h2] at hp2_z ⊢; exact hp2_z
      have hp3' : (!(bv0 && bv1 && bv2 && !bv3) || !bz3) = true := by
        cases h3 : (bv0 && bv1 && bv2 && !bv3) <;> simp [h3] at hp3_z ⊢; exact hp3_z
      rw [hno4, hq_miss_f, hp0', hp1', hp2', hp3']; rfl
    have hle := by
      unfold fourBadFarkasCheck at hf
      dsimp only at hf
      rw [hval] at hf
      exact of_decide_eq_true (by simpa using hf)
    simp only [setUnion, setInter, Uset, z, hX_eq, hD_eq, hpriv_eq,
      bv0, bv1, bv2, bv3, bz0, bz1, bz2, bz3, bq,
      show (0 : Fin 4).val = 0 from rfl, show (1 : Fin 4).val = 1 from rfl,
      show (2 : Fin 4).val = 2 from rfl, show (3 : Fin 4).val = 3 from rfl,
      Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      and_assoc, or_assoc] at hle ⊢
    have heq_ite : ∀ (a b : Prop) [Decidable a] [Decidable b], (a ↔ b) →
        (if a then (1 : Nat) else 0) = (if b then 1 else 0) := fun a b _ _ hh => by
      by_cases h' : a
      · simp only [h', hh.mp h', ↓reduceIte]
      · have hnb : ¬b := fun hb => h' (hh.mpr hb)
        simp only [h', hnb, ↓reduceIte]
    rw [show 42 + 464 + 232 = 738 from rfl]
    refine Nat.le_trans hle ?_
    repeat (first | apply Nat.le_refl | apply Nat.add_le_add | apply Nat.mul_le_mul_left | exact Nat.le_of_eq (heq_ite _ _ (by simp only [and_assoc, or_assoc])))
  -- Sum the pointwise inequality over all vertices
  have hsum := sumWF_le w hpt
  simp only [sumWF_add, sumWF_mul, sumWF_const, sumWF_ind, h.2.2.2.1] at hsum
  have hdw : ∀ a : Fin n, sumW w (adjB G a) = wdeg G w a := fun _ => rfl
  simp only [hdw] at hsum
  have hv0 := wdeg_gt h (v 0); have hv1 := wdeg_gt h (v 1)
  have hv2 := wdeg_gt h (v 2); have hv3 := wdeg_gt h (v 3)
  have hz0d := wdeg_gt h z0; have hz1d := wdeg_gt h z1
  have hz2d := wdeg_gt h z2; have hz3d := wdeg_gt h z3
  have hpq0 := hPQ_bd 0; have hpq1 := hPQ_bd 1; have hpq2 := hPQ_bd 2; have hpq3 := hPQ_bd 3
  have hdx0 := hDX_bd 0; have hdx1 := hDX_bd 1; have hdx2 := hDX_bd 2; have hdx3 := hDX_bd 3
  have hu012 := hU_le 0 1 2 3 (by decide); have hu013 := hU_le 0 1 3 2 (by decide)
  have hu021 := hU_le 0 2 1 3 (by decide); have hu023 := hU_le 0 2 3 1 (by decide)
  have hu031 := hU_le 0 3 1 2 (by decide); have hu032 := hU_le 0 3 2 1 (by decide)
  have hu120 := hU_le 1 2 0 3 (by decide); have hu123 := hU_le 1 2 3 0 (by decide)
  have hu130 := hU_le 1 3 0 2 (by decide); have hu132 := hU_le 1 3 2 0 (by decide)
  have hu230 := hU_le 2 3 0 1 (by decide); have hu231 := hU_le 2 3 1 0 (by decide)
  unfold wdeg at *
  omega

/-- Combined Section 2.2 conclusion: every exterior `K_4` has at most 2 bad indices. -/
theorem badCount_le_two {n : Nat} {G : Rel n} {w : Fin n → Nat} {M : Nat} (h : Hyp G w M)
    {Q : BSet n} (hQind : IsIndep G Q)
    (hQmax : ∀ I : BSet n, (∀ x, I x = true → 0 < w x) → IsIndep G I → sumW w I ≤ sumW w Q)
    {v : Fin 4 → Fin n} (hvQ : ∀ i, Q (v i) = false) (hk : IsK4 G v) :
    badCount G Q v ≤ 2 := by
  unfold badCount
  cases b0 : badB G Q v 0 <;> cases b1 : badB G Q v 1 <;>
  cases b2 : badB G Q v 2 <;> cases b3 : badB G Q v 3
  all_goals try decide
  · exact False.elim (not_three_bad h hQind hQmax hvQ hk (i := 1) (j := 2) (k := 3) (l := 0) (by decide) b1 b2 b3 b0)
  · exact False.elim (not_three_bad h hQind hQmax hvQ hk (i := 0) (j := 2) (k := 3) (l := 1) (by decide) b0 b2 b3 b1)
  · exact False.elim (not_three_bad h hQind hQmax hvQ hk (i := 0) (j := 1) (k := 3) (l := 2) (by decide) b0 b1 b3 b2)
  · exact False.elim (not_three_bad h hQind hQmax hvQ hk (i := 0) (j := 1) (k := 2) (l := 3) (by decide) b0 b1 b2 b3)
  · exact False.elim (not_four_bad h hQind hQmax hk (fun i => by rcases fin4_cov i with rfl | rfl | rfl | rfl <;> assumption))

/-- Red edge in `O = V \ Q`: endpoints share a neighbor in `Q`. -/
def IsRed {n : Nat} (G : Rel n) (Q : BSet n) (u v : Fin n) : Prop :=
  G u v ∧ ∃ q, Q q = true ∧ G q u ∧ G q v

/-- Section 2.3: the red graph on `O = V \ Q` is `K_4`-free. -/
theorem red_k4_free {n : Nat} {G : Rel n} {w : Fin n → Nat} {M : Nat} (h : Hyp G w M)
    {Q : BSet n} (hQind : IsIndep G Q)
    (hQmax : ∀ I : BSet n, (∀ x, I x = true → 0 < w x) → IsIndep G I → sumW w I ≤ sumW w Q) :
    ¬ ∃ v : Fin 4 → Fin n, (∀ i, Q (v i) = false) ∧
      (∀ i j : Fin 4, i ≠ j → IsRed G Q (v i) (v j)) := by
  intro hex0
  let P : Nat → Prop := fun b =>
    ∃ v : Fin 4 → Fin n, (∀ i, Q (v i) = false) ∧
      (∀ i j : Fin 4, i ≠ j → IsRed G Q (v i) (v j)) ∧ badCount G Q v = b
  have hex : ∃ b, P b := by obtain ⟨v, hvQ, hr⟩ := hex0; exact ⟨badCount G Q v, v, hvQ, hr, rfl⟩
  have hbd : ∀ b, P b → b ≤ 2 := by
    rintro b ⟨v, hvQ, hr, rfl⟩
    exact badCount_le_two h hQind hQmax hvQ (fun i j hij => (hr i j hij).1)
  obtain ⟨b, ⟨v0, hv0Q, hr0, hb0⟩, hmax⟩ := exists_max_nat P 2 hex hbd
  -- Helper: given a maximal red K4 v, permute Fin 4 so bad indices are 0..b-1
  have hperm_aux : ∃ v : Fin 4 → Fin n, (∀ i, Q (v i) = false) ∧
      (∀ i j : Fin 4, i ≠ j → IsRed G Q (v i) (v j)) ∧ badCount G Q v = b ∧
      (∀ i : Fin 4, badB G Q v i = decide (i.val < b)) := by
    have hble : b ≤ 2 := hbd b ⟨v0, hv0Q, hr0, hb0⟩
    have hcnt : (if badB G Q v0 0 then 1 else 0) + (if badB G Q v0 1 then 1 else 0) +
        (if badB G Q v0 2 then 1 else 0) + (if badB G Q v0 3 then 1 else 0) = b := hb0
    have mk : ∀ σ : Fin 4 → Fin 4, (∀ i j, σ i = σ j → i = j) →
        (∀ i, badB G Q v0 (σ i) = decide (i.val < b)) →
        ∃ v : Fin 4 → Fin n, (∀ i, Q (v i) = false) ∧
          (∀ i j : Fin 4, i ≠ j → IsRed G Q (v i) (v j)) ∧ badCount G Q v = b ∧
          (∀ i : Fin 4, badB G Q v i = decide (i.val < b)) := fun σ hσ hbd_eq => by
      let v : Fin 4 → Fin n := fun i => v0 (σ i)
      have hsurj : ∀ j : Fin 4, ∃ k : Fin 4, σ k = j := by
        intro j
        have hcard : ∀ (y : Fin 4), y ≠ σ 0 → y ≠ σ 1 → y ≠ σ 2 → y ≠ σ 3 → False := by
          intro y e0 e1 e2 e3
          have s0 := fin4_cov (σ 0); have s1 := fin4_cov (σ 1)
          have s2 := fin4_cov (σ 2); have s3 := fin4_cov (σ 3)
          have sy := fin4_cov y
          have h01 : σ 0 ≠ σ 1 := fun e => absurd (hσ 0 1 e) (by decide)
          have h02 : σ 0 ≠ σ 2 := fun e => absurd (hσ 0 2 e) (by decide)
          have h03 : σ 0 ≠ σ 3 := fun e => absurd (hσ 0 3 e) (by decide)
          have h12 : σ 1 ≠ σ 2 := fun e => absurd (hσ 1 2 e) (by decide)
          have h13 : σ 1 ≠ σ 3 := fun e => absurd (hσ 1 3 e) (by decide)
          have h23 : σ 2 ≠ σ 3 := fun e => absurd (hσ 2 3 e) (by decide)
          have := (σ 0).isLt; have := (σ 1).isLt; have := (σ 2).isLt; have := (σ 3).isLt
          have : (σ 0).val ≠ (σ 1).val := fun e => h01 (Fin.ext e)
          have : (σ 0).val ≠ (σ 2).val := fun e => h02 (Fin.ext e)
          have : (σ 0).val ≠ (σ 3).val := fun e => h03 (Fin.ext e)
          have : (σ 1).val ≠ (σ 2).val := fun e => h12 (Fin.ext e)
          have : (σ 1).val ≠ (σ 3).val := fun e => h13 (Fin.ext e)
          have : (σ 2).val ≠ (σ 3).val := fun e => h23 (Fin.ext e)
          have : y.val ≠ (σ 0).val := fun e => e0 (Fin.ext e)
          have : y.val ≠ (σ 1).val := fun e => e1 (Fin.ext e)
          have : y.val ≠ (σ 2).val := fun e => e2 (Fin.ext e)
          have : y.val ≠ (σ 3).val := fun e => e3 (Fin.ext e)
          omega
        by_cases e0 : j = σ 0; · exact ⟨0, e0.symm⟩
        by_cases e1 : j = σ 1; · exact ⟨1, e1.symm⟩
        by_cases e2 : j = σ 2; · exact ⟨2, e2.symm⟩
        by_cases e3 : j = σ 3; · exact ⟨3, e3.symm⟩
        exact False.elim (hcard j e0 e1 e2 e3)
      have hpriv_eq : ∀ i u, privB G v i u = privB G v0 (σ i) u := fun i u => by
        apply Bool.eq_iff_iff.mpr
        simp only [mem_privB_iff, v]
        constructor <;> rintro ⟨hn, hall⟩
        · refine ⟨hn, fun j hj => ?_⟩
          obtain ⟨k, rfl⟩ := hsurj j
          exact hall k (fun hki => hj (hki ▸ rfl))
        · exact ⟨hn, fun k hki => hall (σ k) (fun e => hki (hσ k i e))⟩
      have hbad_eq : ∀ i, badB G Q v i = decide (i.val < b) := fun i => by
        have : badB G Q v i = badB G Q v0 (σ i) := by
          apply Bool.eq_iff_iff.mpr; simp [mem_badB_iff, hpriv_eq]
        rw [this, hbd_eq i]
      refine ⟨v, fun i => hv0Q (σ i), fun i j hij => hr0 (σ i) (σ j) (fun e => hij (hσ i j e)), ?_, hbad_eq⟩
      unfold badCount; simp only [hbad_eq]
      have aux_cnt : ∀ k : Nat, k ≤ 2 →
          (if decide ((0 : Fin 4).val < k) = true then 1 else 0) +
          (if decide ((1 : Fin 4).val < k) = true then 1 else 0) +
          (if decide ((2 : Fin 4).val < k) = true then 1 else 0) +
          (if decide ((3 : Fin 4).val < k) = true then 1 else 0) = k := by
        intro k hk; rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> decide
      exact aux_cnt b hble
    cases c0 : badB G Q v0 0 <;> cases c1 : badB G Q v0 1 <;>
    cases c2 : badB G Q v0 2 <;> cases c3 : badB G Q v0 3 <;>
    simp only [c0, c1, c2, c3, ↓reduceIte, Bool.false_eq_true] at hcnt <;> try omega
    · exact mk id (fun _ _ e => e) (by intro i; rw [← hcnt]; rcases fin4_cov i with rfl | rfl | rfl | rfl <;> simp [c0, c1, c2, c3])
    · exact mk (fun i => match i.val with | 0 => 3 | 1 => 1 | 2 => 2 | _ => 0) (by decide) (by intro i; rw [← hcnt]; rcases fin4_cov i with rfl | rfl | rfl | rfl <;> simp [c0, c1, c2, c3] <;> decide)
    · exact mk (fun i => match i.val with | 0 => 2 | 1 => 1 | 2 => 0 | _ => 3) (by decide) (by intro i; rw [← hcnt]; rcases fin4_cov i with rfl | rfl | rfl | rfl <;> simp [c0, c1, c2, c3] <;> decide)
    · exact mk (fun i => match i.val with | 0 => 2 | 1 => 3 | 2 => 0 | _ => 1) (by decide) (by intro i; rw [← hcnt]; rcases fin4_cov i with rfl | rfl | rfl | rfl <;> simp [c0, c1, c2, c3] <;> decide)
    · exact mk (fun i => match i.val with | 0 => 1 | 1 => 0 | 2 => 2 | _ => 3) (by decide) (by intro i; rw [← hcnt]; rcases fin4_cov i with rfl | rfl | rfl | rfl <;> simp [c0, c1, c2, c3] <;> decide)
    · exact mk (fun i => match i.val with | 0 => 1 | 1 => 3 | 2 => 2 | _ => 0) (by decide) (by intro i; rw [← hcnt]; rcases fin4_cov i with rfl | rfl | rfl | rfl <;> simp [c0, c1, c2, c3] <;> decide)
    · exact mk (fun i => match i.val with | 0 => 1 | 1 => 2 | 2 => 0 | _ => 3) (by decide) (by intro i; rw [← hcnt]; rcases fin4_cov i with rfl | rfl | rfl | rfl <;> simp [c0, c1, c2, c3] <;> decide)
    · exact mk id (fun _ _ e => e) (by intro i; rw [← hcnt]; rcases fin4_cov i with rfl | rfl | rfl | rfl <;> simp [c0, c1, c2, c3] <;> decide)
    · exact mk (fun i => match i.val with | 0 => 0 | 1 => 3 | 2 => 2 | _ => 1) (by decide) (by intro i; rw [← hcnt]; rcases fin4_cov i with rfl | rfl | rfl | rfl <;> simp [c0, c1, c2, c3] <;> decide)
    · exact mk (fun i => match i.val with | 0 => 0 | 1 => 2 | 2 => 1 | _ => 3) (by decide) (by intro i; rw [← hcnt]; rcases fin4_cov i with rfl | rfl | rfl | rfl <;> simp [c0, c1, c2, c3] <;> decide)
    · exact mk id (fun _ _ e => e) (by intro i; rw [← hcnt]; rcases fin4_cov i with rfl | rfl | rfl | rfl <;> simp [c0, c1, c2, c3] <;> decide)
  obtain ⟨v, hvQ, hr, hb_eq, hbad⟩ := hperm_aux
  have hk : IsK4 G v := fun i j hij => (hr i j hij).1
  have hsp := sum_priv_gt h hk
  have ha_lt := indep_lt h hQind
  have ha_gt : 2 * M < sumW w Q := by
    have := hQmax _ (fun x _ => h.2.2.2.2.1 x) (privB_indep h.2.1 hk 0)
    have := hQmax _ (fun x _ => h.2.2.2.2.1 x) (privB_indep h.2.1 hk 1)
    have := hQmax _ (fun x _ => h.2.2.2.2.1 x) (privB_indep h.2.1 hk 2)
    have := hQmax _ (fun x _ => h.2.2.2.2.1 x) (privB_indep h.2.1 hk 3)
    omega
  -- Replacement helper: replacing v j (j ∈ {2,3} or any j) with y ∈ P_j keeps K' exterior and red
  have hb_cases : b = 0 ∨ b = 1 ∨ b = 2 := by have := hbd b ⟨v, hvQ, hr, hb_eq⟩; omega
  rcases hb_cases with rfl | rfl | rfl
  · -- Case b = 0: two disjoint red edges (0,1) and (2,3)
    obtain ⟨w12, hw12Q, hw12_0, hw12_1⟩ := (hr 0 1 (by decide)).2
    obtain ⟨w34, hw34Q, hw34_2, hw34_3⟩ := (hr 2 3 (by decide)).2
    -- Since all 4 indices are good, w12 misses both v2, v3 and w34 misses both v0, v1
    have hw_miss : ∀ (q0 : Fin n), Q q0 = true → ∀ a b c d : Fin 4,
        (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) →
        G q0 (v a) → G q0 (v b) → ¬ G q0 (v c) ∧ ¬ G q0 (v d) :=
      fun q0 hq0 a b c d hd ha hb => by
        have hnot_both : ¬ (G q0 (v c) ∧ G q0 (v d)) := fun ⟨hc, hd'⟩ => by
          have hall : ∀ r : Fin 4, G (v r) q0 := fun r => by
            have : r = a ∨ r = b ∨ r = c ∨ r = d := fin4_cov4 a b c d r hd
            rcases this with rfl | rfl | rfl | rfl
            · exact h.1.2 _ _ ha
            · exact h.1.2 _ _ hb
            · exact h.1.2 _ _ hc
            · exact h.1.2 _ _ hd'
          exact h.2.1 (v 0) (v 1) (v 2) (v 3) q0
            (hk 0 1 (by decide)) (hk 0 2 (by decide)) (hk 0 3 (by decide)) (hall 0)
            (hk 1 2 (by decide)) (hk 1 3 (by decide)) (hall 1)
            (hk 2 3 (by decide)) (hall 2) (hall 3)
        constructor
        · intro hc
          have hnd : ¬ G q0 (v d) := fun hd' => hnot_both ⟨hc, hd'⟩
          have hp : privB G v d q0 = true := (mem_privB_iff G v d q0).mpr
            ⟨fun hh => hnd (h.1.2 _ _ hh), fun r hr => by
              have : r = a ∨ r = b ∨ r = c := by
                rcases fin4_cov4 a b c d r hd with rfl | rfl | rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr rfl)
                · exact absurd rfl hr
              rcases this with rfl | rfl | rfl
              · exact h.1.2 _ _ ha
              · exact h.1.2 _ _ hb
              · exact h.1.2 _ _ hc⟩
          have hf := (not_badB_iff G Q v d).mp (by rw [hbad d]; simp) q0 hq0
          rw [hf] at hp; cases hp
        · intro hd'
          have hnc : ¬ G q0 (v c) := fun hc => hnot_both ⟨hc, hd'⟩
          have hp : privB G v c q0 = true := (mem_privB_iff G v c q0).mpr
            ⟨fun hh => hnc (h.1.2 _ _ hh), fun r hr => by
              have : r = a ∨ r = b ∨ r = d := by
                rcases fin4_cov4 a b c d r hd with rfl | rfl | rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact absurd rfl hr
                · exact Or.inr (Or.inr rfl)
              rcases this with rfl | rfl | rfl
              · exact h.1.2 _ _ ha
              · exact h.1.2 _ _ hb
              · exact h.1.2 _ _ hd'⟩
          have hf := (not_badB_iff G Q v c).mp (by rw [hbad c]; simp) q0 hq0
          rw [hf] at hp; cases hp
    have hw12_m := hw_miss w12 hw12Q 0 1 2 3 (by decide) hw12_0 hw12_1
    have hw34_m := hw_miss w34 hw34Q 2 3 0 1 (by decide) hw34_2 hw34_3
    have hno_both : ∀ j : Fin 4, ∀ y : Fin n, privB G v j y = true →
        ¬ (G w12 y ∧ G w34 y) := fun j y hyP ⟨hy12, hy34⟩ => by
      have hy := (mem_privB_iff G v j y).mp hyP
      have hyQ : Q y = false := by
        have := (not_badB_iff G Q v j).mp (by rw [hbad j]; simp)
        cases hQy : Q y
        · rfl
        · rw [this y hQy] at hyP; cases hyP
      let v' : Fin 4 → Fin n := fun i => if i = j then y else v i
      have hv'Q : ∀ i, Q (v' i) = false := fun i => by
        by_cases hij : i = j
        · simp [v', hij, hyQ]
        · simp [v', hij, hvQ i]
      have hr' : ∀ i1 i2 : Fin 4, i1 ≠ i2 → IsRed G Q (v' i1) (v' i2) := fun i1 i2 hne => by
        by_cases h1 : i1 = j
        · subst h1
          have h2 : i2 ≠ i1 := hne.symm
          simp only [v', ↓reduceIte, h2]
          refine ⟨h.1.2 _ _ (hy.2 i2 h2), ?_⟩
          rcases fin4_cov i1 with rfl | rfl | rfl | rfl <;> rcases fin4_cov i2 with rfl | rfl | rfl | rfl <;> first | exact absurd rfl h2 | exact ⟨w34, hw34Q, hy34, hw34_2⟩ | exact ⟨w34, hw34Q, hy34, hw34_3⟩ | exact ⟨w12, hw12Q, hy12, hw12_0⟩ | exact ⟨w12, hw12Q, hy12, hw12_1⟩
        · by_cases h2 : i2 = j
          · subst h2
            simp only [v', ↓reduceIte, h1]
            refine ⟨hy.2 i1 h1, ?_⟩
            rcases fin4_cov i2 with rfl | rfl | rfl | rfl <;> rcases fin4_cov i1 with rfl | rfl | rfl | rfl <;> first | exact absurd rfl h1 | exact ⟨w34, hw34Q, hw34_2, hy34⟩ | exact ⟨w34, hw34Q, hw34_3, hy34⟩ | exact ⟨w12, hw12Q, hw12_0, hy12⟩ | exact ⟨w12, hw12Q, hw12_1, hy12⟩
          · simp only [v', h1, h2, ↓reduceIte]; exact hr i1 i2 hne
      -- Partner of j becomes bad via w34 (if j ∈ {0,1}) or w12 (if j ∈ {2,3})
      have hwit : ∃ p : Fin 4, badB G Q v' p = true := by
        rcases fin4_cov j with rfl | rfl | rfl | rfl
        · exact ⟨1, (mem_badB_iff G Q v' 1).mpr ⟨w34, hw34Q, (mem_privB_iff G v' 1 w34).mpr
            ⟨by simp only [v', show (1 : Fin 4) ≠ 0 by decide, ↓reduceIte]; exact fun hh => hw34_m.2 (h.1.2 _ _ hh), fun k hk' => by
              rcases fin4_cov k with rfl | rfl | rfl | rfl <;> simp only [v', ↓reduceIte, show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide] <;> first | exact absurd rfl hk' | exact h.1.2 _ _ hy34 | exact h.1.2 _ _ hw34_2 | exact h.1.2 _ _ hw34_3⟩⟩⟩
        · exact ⟨0, (mem_badB_iff G Q v' 0).mpr ⟨w34, hw34Q, (mem_privB_iff G v' 0 w34).mpr
            ⟨by simp only [v', show (0 : Fin 4) ≠ 1 by decide, ↓reduceIte]; exact fun hh => hw34_m.1 (h.1.2 _ _ hh), fun k hk' => by
              rcases fin4_cov k with rfl | rfl | rfl | rfl <;> simp only [v', ↓reduceIte, show (2 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 1 by decide] <;> first | exact absurd rfl hk' | exact h.1.2 _ _ hy34 | exact h.1.2 _ _ hw34_2 | exact h.1.2 _ _ hw34_3⟩⟩⟩
        · exact ⟨3, (mem_badB_iff G Q v' 3).mpr ⟨w12, hw12Q, (mem_privB_iff G v' 3 w12).mpr
            ⟨by simp only [v', show (3 : Fin 4) ≠ 2 by decide, ↓reduceIte]; exact fun hh => hw12_m.2 (h.1.2 _ _ hh), fun k hk' => by
              rcases fin4_cov k with rfl | rfl | rfl | rfl <;> simp only [v', ↓reduceIte, show (0 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 2 by decide] <;> first | exact absurd rfl hk' | exact h.1.2 _ _ hy12 | exact h.1.2 _ _ hw12_0 | exact h.1.2 _ _ hw12_1⟩⟩⟩
        · exact ⟨2, (mem_badB_iff G Q v' 2).mpr ⟨w12, hw12Q, (mem_privB_iff G v' 2 w12).mpr
            ⟨by simp only [v', show (2 : Fin 4) ≠ 3 by decide, ↓reduceIte]; exact fun hh => hw12_m.1 (h.1.2 _ _ hh), fun k hk' => by
              rcases fin4_cov k with rfl | rfl | rfl | rfl <;> simp only [v', ↓reduceIte, show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 3 by decide] <;> first | exact absurd rfl hk' | exact h.1.2 _ _ hy12 | exact h.1.2 _ _ hw12_0 | exact h.1.2 _ _ hw12_1⟩⟩⟩
      obtain ⟨p, hp⟩ := hwit
      have hbad1 : 1 ≤ badCount G Q v' := by
        unfold badCount; rcases fin4_cov p with rfl | rfl | rfl | rfl <;> simp [hp] <;> omega
      have := hmax (badCount G Q v') ⟨v', hv'Q, hr', rfl⟩
      omega
    have hpt : ∀ u : Fin n,
        (if privB G v 0 u then 1 else 0) + (if privB G v 1 u then 1 else 0) +
        (if privB G v 2 u then 1 else 0) + (if privB G v 3 u then 1 else 0) +
        (if Q u then 1 else 0) ≤
        (if setCompl (nbrB G w12) u then 1 else 0) + (if setCompl (nbrB G w34) u then 1 else 0) := by
      intro u
      have hp_excl : ∀ i j : Fin 4, i ≠ j → ¬ (privB G v i u = true ∧ privB G v j u = true) :=
        fun _ _ hij => privB_disj hij u
      cases hQu : Q u
      · cases p0 : privB G v 0 u
        · cases p1 : privB G v 1 u
          · cases p2 : privB G v 2 u
            · cases p3 : privB G v 3 u
              · simp
              · by_cases h12 : G w12 u
                · have h34 : ¬ G w34 u := fun h' => hno_both 3 u p3 ⟨h12, h'⟩
                  simp [setCompl, nbrB, adjB_false_iff, h34]
                · simp [setCompl, nbrB, adjB_false_iff, h12]
            · have np3 : privB G v 3 u = false := by cases h' : privB G v 3 u; rfl; exact False.elim (privB_disj (by decide) u ⟨p2, h'⟩)
              by_cases h12 : G w12 u
              · have h34 : ¬ G w34 u := fun h' => hno_both 2 u p2 ⟨h12, h'⟩
                simp [np3, setCompl, nbrB, adjB_false_iff, h34]
              · simp [np3, setCompl, nbrB, adjB_false_iff, h12]
          · have np2 : privB G v 2 u = false := by cases h' : privB G v 2 u; rfl; exact False.elim (privB_disj (by decide) u ⟨p1, h'⟩)
            have np3 : privB G v 3 u = false := by cases h' : privB G v 3 u; rfl; exact False.elim (privB_disj (by decide) u ⟨p1, h'⟩)
            by_cases h12 : G w12 u
            · have h34 : ¬ G w34 u := fun h' => hno_both 1 u p1 ⟨h12, h'⟩
              simp [np2, np3, setCompl, nbrB, adjB_false_iff, h34]
            · simp [np2, np3, setCompl, nbrB, adjB_false_iff, h12]
        · have np1 : privB G v 1 u = false := by cases h' : privB G v 1 u; rfl; exact False.elim (privB_disj (by decide) u ⟨p0, h'⟩)
          have np2 : privB G v 2 u = false := by cases h' : privB G v 2 u; rfl; exact False.elim (privB_disj (by decide) u ⟨p0, h'⟩)
          have np3 : privB G v 3 u = false := by cases h' : privB G v 3 u; rfl; exact False.elim (privB_disj (by decide) u ⟨p0, h'⟩)
          by_cases h12 : G w12 u
          · have h34 : ¬ G w34 u := fun h' => hno_both 0 u p0 ⟨h12, h'⟩
            simp [np1, np2, np3, setCompl, nbrB, adjB_false_iff, h34]
          · simp [np1, np2, np3, setCompl, nbrB, adjB_false_iff, h12]
      · have m12 : setCompl (nbrB G w12) u = true := by
          simp [setCompl, nbrB, adjB_false_iff, hQind w12 u hw12Q hQu]
        have m34 : setCompl (nbrB G w34) u = true := by
          simp [setCompl, nbrB, adjB_false_iff, hQind w34 u hw34Q hQu]
        have np0 : privB G v 0 u = false := (not_badB_iff G Q v 0).mp (by rw [hbad 0]; decide) u hQu
        have np1 : privB G v 1 u = false := (not_badB_iff G Q v 1).mp (by rw [hbad 1]; decide) u hQu
        have np2 : privB G v 2 u = false := (not_badB_iff G Q v 2).mp (by rw [hbad 2]; decide) u hQu
        have np3 : privB G v 3 u = false := (not_badB_iff G Q v 3).mp (by rw [hbad 3]; decide) u hQu
        simp [m12, m34, np0, np1, np2, np3]
    have hsum := sumWF_le w hpt
    rw [sumWF_add, sumWF_add, sumWF_add, sumWF_add, sumWF_add] at hsum
    simp only [sumWF_ind] at hsum
    have := miss_lt h w12; have := miss_lt h w34
    omega
  · -- Case b = 1: bad = {0}, good = {1,2,3}
    obtain ⟨z0, hz0Q, hz0P⟩ := (mem_badB_iff G Q v 0).mp (by rw [hbad 0]; decide)
    obtain ⟨w12, hw12Q, hw12_0, hw12_1⟩ := (hr 0 1 (by decide)).2
    have hw12_m2 : ¬ G w12 (v 2) := fun h2 => by
      by_cases h3 : G w12 (v 3)
      · exact h.2.1 (v 0) (v 1) (v 2) (v 3) w12
          (hk 0 1 (by decide)) (hk 0 2 (by decide)) (hk 0 3 (by decide)) (h.1.2 _ _ hw12_0)
          (hk 1 2 (by decide)) (hk 1 3 (by decide)) (h.1.2 _ _ hw12_1)
          (hk 2 3 (by decide)) (h.1.2 _ _ h2) (h.1.2 _ _ h3)
      · have hp3 : privB G v 3 w12 = true := (mem_privB_iff G v 3 w12).mpr
          ⟨fun hh => h3 (h.1.2 _ _ hh), fun k hk' => by
            rcases fin4_cov k with rfl | rfl | rfl | rfl; exact h.1.2 _ _ hw12_0; exact h.1.2 _ _ hw12_1; exact h.1.2 _ _ h2; exact absurd rfl hk'⟩
        have hf := (not_badB_iff G Q v 3).mp (by rw [hbad 3]; decide) w12 hw12Q
        rw [hf] at hp3; cases hp3
    have hw12_m3 : ¬ G w12 (v 3) := fun h3 => by
      have hp2 : privB G v 2 w12 = true := (mem_privB_iff G v 2 w12).mpr
        ⟨fun hh => hw12_m2 (h.1.2 _ _ hh), fun k hk' => by
          rcases fin4_cov k with rfl | rfl | rfl | rfl; exact h.1.2 _ _ hw12_0; exact h.1.2 _ _ hw12_1; exact absurd rfl hk'; exact h.1.2 _ _ h3⟩
      have hf := (not_badB_iff G Q v 2).mp (by rw [hbad 2]; decide) w12 hw12Q
      rw [hf] at hp2; cases hp2
    have hno_both : ∀ (j : Fin 4), (j = 2 ∨ j = 3) → ∀ y : Fin n, privB G v j y = true →
        ¬ (G w12 y ∧ G z0 y) := fun j hj y hyP ⟨hy12, hy0⟩ => by
      have hy := (mem_privB_iff G v j y).mp hyP
      have hyQ : Q y = false := by
        have hf := (not_badB_iff G Q v j).mp (by rcases hj with rfl | rfl <;> (rw [hbad]; decide))
        cases hQy : Q y
        · rfl
        · rw [hf y hQy] at hyP; cases hyP
      let v' : Fin 4 → Fin n := fun i => if i = j then y else v i
      have hv'Q : ∀ i, Q (v' i) = false := fun i => by
        by_cases hij : i = j
        · simp [v', hij, hyQ]
        · simp [v', hij, hvQ i]
      have hz0_v := (mem_privB_iff G v 0 z0).mp hz0P
      have hr' : ∀ i1 i2 : Fin 4, i1 ≠ i2 → IsRed G Q (v' i1) (v' i2) := fun i1 i2 hne => by
        by_cases h1 : i1 = j
        · subst h1
          simp only [v', ↓reduceIte, hne.symm]
          refine ⟨h.1.2 _ _ (hy.2 i2 hne.symm), ?_⟩
          rcases hj with rfl | rfl <;> rcases fin4_cov i2 with rfl | rfl | rfl | rfl <;>
            first | exact absurd rfl hne.symm | exact ⟨w12, hw12Q, hy12, hw12_0⟩ | exact ⟨w12, hw12Q, hy12, hw12_1⟩ | exact ⟨z0, hz0Q, hy0, h.1.2 _ _ (hz0_v.2 _ (by decide))⟩
        · by_cases h2 : i2 = j
          · subst h2
            simp only [v', ↓reduceIte, h1]
            refine ⟨hy.2 i1 h1, ?_⟩
            rcases hj with rfl | rfl <;> rcases fin4_cov i1 with rfl | rfl | rfl | rfl <;>
              first | exact absurd rfl h1 | exact ⟨w12, hw12Q, hw12_0, hy12⟩ | exact ⟨w12, hw12Q, hw12_1, hy12⟩ | exact ⟨z0, hz0Q, h.1.2 _ _ (hz0_v.2 _ (by decide)), hy0⟩
          · simp only [v', h1, h2, ↓reduceIte]; exact hr i1 i2 hne
      have hb0' : badB G Q v' 0 = true := (mem_badB_iff G Q v' 0).mpr ⟨z0, hz0Q,
        (mem_privB_iff G v' 0 z0).mpr ⟨by rcases hj with rfl | rfl <;> simp only [v', show (0 : Fin 4) ≠ 2 by decide, show (0 : Fin 4) ≠ 3 by decide, ↓reduceIte] <;> exact hz0_v.1,
          fun k hk' => by
            by_cases hkj : k = j
            · simp only [v', hkj, ↓reduceIte]; exact h.1.2 _ _ hy0
            · simp only [v', hkj, ↓reduceIte]; exact hz0_v.2 k hk'⟩⟩
      have hbp' : ∃ p : Fin 4, (p = 2 ∨ p = 3) ∧ badB G Q v' p = true := by
        rcases hj with rfl | rfl
        · exact ⟨3, Or.inr rfl, (mem_badB_iff G Q v' 3).mpr ⟨w12, hw12Q,
            (mem_privB_iff G v' 3 w12).mpr ⟨by simp only [v', show (3 : Fin 4) ≠ 2 by decide, ↓reduceIte]; exact fun hh => hw12_m3 (h.1.2 _ _ hh), fun k hk' => by
              rcases fin4_cov k with rfl | rfl | rfl | rfl <;> simp only [v', ↓reduceIte, show (0 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 2 by decide] <;> first | exact absurd rfl hk' | exact h.1.2 _ _ hw12_0 | exact h.1.2 _ _ hw12_1 | exact h.1.2 _ _ hy12⟩⟩⟩
        · exact ⟨2, Or.inl rfl, (mem_badB_iff G Q v' 2).mpr ⟨w12, hw12Q,
            (mem_privB_iff G v' 2 w12).mpr ⟨by simp only [v', show (2 : Fin 4) ≠ 3 by decide, ↓reduceIte]; exact fun hh => hw12_m2 (h.1.2 _ _ hh), fun k hk' => by
              rcases fin4_cov k with rfl | rfl | rfl | rfl <;> simp only [v', ↓reduceIte, show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 3 by decide] <;> first | exact absurd rfl hk' | exact h.1.2 _ _ hw12_0 | exact h.1.2 _ _ hw12_1 | exact h.1.2 _ _ hy12⟩⟩⟩
      obtain ⟨p, hp, hbp⟩ := hbp'
      have hge2 : 2 ≤ badCount G Q v' := by
        unfold badCount; rcases hp with rfl | rfl <;> simp only [hb0', hbp, ↓reduceIte] <;> omega
      have := hmax (badCount G Q v') ⟨v', hv'Q, hr', rfl⟩
      omega
    have hpt : ∀ u : Fin n,
        (if privB G v 2 u then 1 else 0) + (if privB G v 3 u then 1 else 0) +
        (if privB G v 0 u then 1 else 0) + 2 * (if Q u then 1 else 0) ≤
        (if setCompl (nbrB G w12) u then 1 else 0) + (if setCompl (nbrB G z0) u then 1 else 0) +
        (if setInter (privB G v 0) Q u then 1 else 0) := by
      intro u
      cases hQu : Q u
      · cases p2 : privB G v 2 u
        · cases p3 : privB G v 3 u
          · cases p0 : privB G v 0 u
            · simp
            · have mz0 : setCompl (nbrB G z0) u = true := by
                simp [setCompl, nbrB, adjB_false_iff, privB_indep h.2.1 hk 0 z0 u hz0P p0]
              simp [mz0]; omega
          · have np0 : privB G v 0 u = false := by
              cases h' : privB G v 0 u; rfl; exact False.elim (privB_disj (by decide) u ⟨h', p3⟩)
            by_cases h12 : G w12 u
            · have hz : ¬ G z0 u := fun h' => hno_both 3 (Or.inr rfl) u p3 ⟨h12, h'⟩
              simp [np0, setCompl, nbrB, adjB_false_iff, hz]; omega
            · simp [np0, setCompl, nbrB, adjB_false_iff, h12]; omega
        · have np3 : privB G v 3 u = false := by
            cases h' : privB G v 3 u; rfl; exact False.elim (privB_disj (by decide) u ⟨p2, h'⟩)
          have np0 : privB G v 0 u = false := by
            cases h' : privB G v 0 u; rfl; exact False.elim (privB_disj (by decide) u ⟨h', p2⟩)
          by_cases h12 : G w12 u
          · have hz : ¬ G z0 u := fun h' => hno_both 2 (Or.inl rfl) u p2 ⟨h12, h'⟩
            simp [np3, np0, setCompl, nbrB, adjB_false_iff, hz]; omega
          · simp [np3, np0, setCompl, nbrB, adjB_false_iff, h12]; omega
      · have np2 : privB G v 2 u = false := (not_badB_iff G Q v 2).mp (by rw [hbad 2]; decide) u hQu
        have np3 : privB G v 3 u = false := (not_badB_iff G Q v 3).mp (by rw [hbad 3]; decide) u hQu
        have m12 : setCompl (nbrB G w12) u = true := by
          simp [setCompl, nbrB, adjB_false_iff, hQind w12 u hw12Q hQu]
        have mz0 : setCompl (nbrB G z0) u = true := by
          simp [setCompl, nbrB, adjB_false_iff, hQind z0 u hz0Q hQu]
        cases p0 : privB G v 0 u <;> simp [np2, np3, m12, mz0, setInter, hQu, p0]
    have hsum := sumWF_le w hpt
    rw [sumWF_add, sumWF_add, sumWF_add, sumWF_mul, sumWF_add, sumWF_add] at hsum
    simp only [sumWF_ind] at hsum
    have := miss_lt h w12; have := miss_lt h z0
    have hq0_le : sumW w (setInter (privB G v 0) Q) ≤ sumW w Q :=
      sumW_le_of_sub w (fun u hu => by simp only [setInter, Bool.and_eq_true] at hu; exact hu.2)
    have hp1_le := hQmax _ (fun x _ => h.2.2.2.2.1 x) (privB_indep h.2.1 hk 1)
    omega
  · -- Case b = 2: bad = {0,1}, good = {2,3}
    obtain ⟨z0, hz0Q, hz0P⟩ := (mem_badB_iff G Q v 0).mp (by rw [hbad 0]; decide)
    obtain ⟨z1, hz1Q, hz1P⟩ := (mem_badB_iff G Q v 1).mp (by rw [hbad 1]; decide)
    obtain ⟨w12, hw12Q, hw12_0, hw12_1⟩ := (hr 0 1 (by decide)).2
    have hw12_m2 : ¬ G w12 (v 2) := fun h2 => by
      by_cases h3 : G w12 (v 3)
      · exact h.2.1 (v 0) (v 1) (v 2) (v 3) w12
          (hk 0 1 (by decide)) (hk 0 2 (by decide)) (hk 0 3 (by decide)) (h.1.2 _ _ hw12_0)
          (hk 1 2 (by decide)) (hk 1 3 (by decide)) (h.1.2 _ _ hw12_1)
          (hk 2 3 (by decide)) (h.1.2 _ _ h2) (h.1.2 _ _ h3)
      · have hp3 : privB G v 3 w12 = true := (mem_privB_iff G v 3 w12).mpr
          ⟨fun hh => h3 (h.1.2 _ _ hh), fun k hk' => by
            rcases fin4_cov k with rfl | rfl | rfl | rfl; exact h.1.2 _ _ hw12_0; exact h.1.2 _ _ hw12_1; exact h.1.2 _ _ h2; exact absurd rfl hk'⟩
        have hf := (not_badB_iff G Q v 3).mp (by rw [hbad 3]; decide) w12 hw12Q
        rw [hf] at hp3; cases hp3
    have hw12_m3 : ¬ G w12 (v 3) := fun h3 => by
      have hp2 : privB G v 2 w12 = true := (mem_privB_iff G v 2 w12).mpr
        ⟨fun hh => hw12_m2 (h.1.2 _ _ hh), fun k hk' => by
          rcases fin4_cov k with rfl | rfl | rfl | rfl; exact h.1.2 _ _ hw12_0; exact h.1.2 _ _ hw12_1; exact absurd rfl hk'; exact h.1.2 _ _ h3⟩
      have hf := (not_badB_iff G Q v 2).mp (by rw [hbad 2]; decide) w12 hw12Q
      rw [hf] at hp2; cases hp2
    have hno_all : ∀ (j : Fin 4), (j = 2 ∨ j = 3) → ∀ y : Fin n, privB G v j y = true →
        ¬ (G w12 y ∧ G z0 y ∧ G z1 y) := fun j hj y hyP ⟨hy12, hy0, hy1⟩ => by
      have hy := (mem_privB_iff G v j y).mp hyP
      have hyQ : Q y = false := by
        have hf := (not_badB_iff G Q v j).mp (by rcases hj with rfl | rfl <;> (rw [hbad]; decide))
        cases hQy : Q y
        · rfl
        · rw [hf y hQy] at hyP; cases hyP
      let v' : Fin 4 → Fin n := fun i => if i = j then y else v i
      have hv'Q : ∀ i, Q (v' i) = false := fun i => by
        by_cases hij : i = j
        · simp [v', hij, hyQ]
        · simp [v', hij, hvQ i]
      have hz0_v := (mem_privB_iff G v 0 z0).mp hz0P
      have hz1_v := (mem_privB_iff G v 1 z1).mp hz1P
      have hr' : ∀ i1 i2 : Fin 4, i1 ≠ i2 → IsRed G Q (v' i1) (v' i2) := fun i1 i2 hne => by
        by_cases h1 : i1 = j
        · subst h1
          simp only [v', ↓reduceIte, hne.symm]
          refine ⟨h.1.2 _ _ (hy.2 i2 hne.symm), ?_⟩
          rcases hj with rfl | rfl <;> rcases fin4_cov i2 with rfl | rfl | rfl | rfl <;>
            first | exact absurd rfl hne.symm | exact ⟨w12, hw12Q, hy12, hw12_0⟩ | exact ⟨w12, hw12Q, hy12, hw12_1⟩ | exact ⟨z0, hz0Q, hy0, h.1.2 _ _ (hz0_v.2 _ (by decide))⟩
        · by_cases h2 : i2 = j
          · subst h2
            simp only [v', ↓reduceIte, h1]
            refine ⟨hy.2 i1 h1, ?_⟩
            rcases hj with rfl | rfl <;> rcases fin4_cov i1 with rfl | rfl | rfl | rfl <;>
              first | exact absurd rfl h1 | exact ⟨w12, hw12Q, hw12_0, hy12⟩ | exact ⟨w12, hw12Q, hw12_1, hy12⟩ | exact ⟨z0, hz0Q, h.1.2 _ _ (hz0_v.2 _ (by decide)), hy0⟩
          · simp only [v', h1, h2, ↓reduceIte]; exact hr i1 i2 hne
      have hb0' : badB G Q v' 0 = true := (mem_badB_iff G Q v' 0).mpr ⟨z0, hz0Q,
        (mem_privB_iff G v' 0 z0).mpr ⟨by rcases hj with rfl | rfl <;> simp only [v', show (0 : Fin 4) ≠ 2 by decide, show (0 : Fin 4) ≠ 3 by decide, ↓reduceIte] <;> exact hz0_v.1,
          fun k hk' => by
            by_cases hkj : k = j
            · simp only [v', hkj, ↓reduceIte]; exact h.1.2 _ _ hy0
            · simp only [v', hkj, ↓reduceIte]; exact hz0_v.2 k hk'⟩⟩
      have hb1' : badB G Q v' 1 = true := (mem_badB_iff G Q v' 1).mpr ⟨z1, hz1Q,
        (mem_privB_iff G v' 1 z1).mpr ⟨by rcases hj with rfl | rfl <;> simp only [v', show (1 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 3 by decide, ↓reduceIte] <;> exact hz1_v.1,
          fun k hk' => by
            by_cases hkj : k = j
            · simp only [v', hkj, ↓reduceIte]; exact h.1.2 _ _ hy1
            · simp only [v', hkj, ↓reduceIte]; exact hz1_v.2 k hk'⟩⟩
      have hge3 : 3 ≤ badCount G Q v' := by
        unfold badCount
        rcases hj with rfl | rfl
        · have hb3' : badB G Q v' 3 = true := (mem_badB_iff G Q v' 3).mpr ⟨w12, hw12Q,
            (mem_privB_iff G v' 3 w12).mpr ⟨by simp only [v', show (3 : Fin 4) ≠ 2 by decide, ↓reduceIte]; exact fun hh => hw12_m3 (h.1.2 _ _ hh), fun k hk' => by
              rcases fin4_cov k with rfl | rfl | rfl | rfl <;> simp only [v', ↓reduceIte, show (0 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 2 by decide] <;> first | exact absurd rfl hk' | exact h.1.2 _ _ hw12_0 | exact h.1.2 _ _ hw12_1 | exact h.1.2 _ _ hy12⟩⟩
          simp [hb0', hb1', hb3']
        · have hb2' : badB G Q v' 2 = true := (mem_badB_iff G Q v' 2).mpr ⟨w12, hw12Q,
            (mem_privB_iff G v' 2 w12).mpr ⟨by simp only [v', show (2 : Fin 4) ≠ 3 by decide, ↓reduceIte]; exact fun hh => hw12_m2 (h.1.2 _ _ hh), fun k hk' => by
              rcases fin4_cov k with rfl | rfl | rfl | rfl <;> simp only [v', ↓reduceIte, show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 3 by decide] <;> first | exact absurd rfl hk' | exact h.1.2 _ _ hw12_0 | exact h.1.2 _ _ hw12_1 | exact h.1.2 _ _ hy12⟩⟩
          simp [hb0', hb1', hb2']
      have := hmax (badCount G Q v') ⟨v', hv'Q, hr', rfl⟩
      omega
    have hpt : ∀ u : Fin n,
        (if privB G v 2 u then 1 else 0) + (if privB G v 3 u then 1 else 0) +
        (if privB G v 0 u then 1 else 0) + (if privB G v 1 u then 1 else 0) +
        3 * (if Q u then 1 else 0) ≤
        (if setCompl (nbrB G w12) u then 1 else 0) + (if setCompl (nbrB G z0) u then 1 else 0) +
        (if setCompl (nbrB G z1) u then 1 else 0) +
        (if setInter (privB G v 0) Q u then 1 else 0) + (if setInter (privB G v 1) Q u then 1 else 0) := by
      intro u
      cases hQu : Q u
      · cases p2 : privB G v 2 u
        · cases p3 : privB G v 3 u
          · cases p0 : privB G v 0 u
            · cases p1 : privB G v 1 u
              · simp
              · have mz1 : setCompl (nbrB G z1) u = true := by
                  simp [setCompl, nbrB, adjB_false_iff, privB_indep h.2.1 hk 1 z1 u hz1P p1]
                simp [mz1]; omega
            · have np1 : privB G v 1 u = false := by
                cases h' : privB G v 1 u; rfl; exact False.elim (privB_disj (by decide) u ⟨p0, h'⟩)
              have mz0 : setCompl (nbrB G z0) u = true := by
                simp [setCompl, nbrB, adjB_false_iff, privB_indep h.2.1 hk 0 z0 u hz0P p0]
              simp [np1, mz0]; omega
          · have np0 : privB G v 0 u = false := by
              cases h' : privB G v 0 u; rfl; exact False.elim (privB_disj (by decide) u ⟨h', p3⟩)
            have np1 : privB G v 1 u = false := by
              cases h' : privB G v 1 u; rfl; exact False.elim (privB_disj (by decide) u ⟨h', p3⟩)
            by_cases h12 : G w12 u
            · by_cases h0 : G z0 u
              · have h1 : ¬ G z1 u := fun h' => hno_all 3 (Or.inr rfl) u p3 ⟨h12, h0, h'⟩
                simp [np0, np1, setCompl, nbrB, adjB_false_iff, h1]; omega
              · simp [np0, np1, setCompl, nbrB, adjB_false_iff, h0]; omega
            · simp [np0, np1, setCompl, nbrB, adjB_false_iff, h12]; omega
        · have np3 : privB G v 3 u = false := by
            cases h' : privB G v 3 u; rfl; exact False.elim (privB_disj (by decide) u ⟨p2, h'⟩)
          have np0 : privB G v 0 u = false := by
            cases h' : privB G v 0 u; rfl; exact False.elim (privB_disj (by decide) u ⟨h', p2⟩)
          have np1 : privB G v 1 u = false := by
            cases h' : privB G v 1 u; rfl; exact False.elim (privB_disj (by decide) u ⟨h', p2⟩)
          by_cases h12 : G w12 u
          · by_cases h0 : G z0 u
            · have h1 : ¬ G z1 u := fun h' => hno_all 2 (Or.inl rfl) u p2 ⟨h12, h0, h'⟩
              simp [np3, np0, np1, setCompl, nbrB, adjB_false_iff, h1]; omega
            · simp [np3, np0, np1, setCompl, nbrB, adjB_false_iff, h0]; omega
          · simp [np3, np0, np1, setCompl, nbrB, adjB_false_iff, h12]; omega
      · have np2 : privB G v 2 u = false := (not_badB_iff G Q v 2).mp (by rw [hbad 2]; decide) u hQu
        have np3 : privB G v 3 u = false := (not_badB_iff G Q v 3).mp (by rw [hbad 3]; decide) u hQu
        have m12 : setCompl (nbrB G w12) u = true := by
          simp [setCompl, nbrB, adjB_false_iff, hQind w12 u hw12Q hQu]
        have mz0 : setCompl (nbrB G z0) u = true := by
          simp [setCompl, nbrB, adjB_false_iff, hQind z0 u hz0Q hQu]
        have mz1 : setCompl (nbrB G z1) u = true := by
          simp [setCompl, nbrB, adjB_false_iff, hQind z1 u hz1Q hQu]
        cases p0 : privB G v 0 u <;> cases p1 : privB G v 1 u <;>
          simp [np2, np3, m12, mz0, mz1, setInter, hQu, p0, p1]
    have hsum := sumWF_le w hpt
    rw [sumWF_add, sumWF_add, sumWF_add, sumWF_add, sumWF_mul,
        sumWF_add, sumWF_add, sumWF_add, sumWF_add] at hsum
    simp only [sumWF_ind] at hsum
    have := miss_lt h w12; have := miss_lt h z0; have := miss_lt h z1
    have hq_disj : sumW w (setInter (privB G v 0) Q) + sumW w (setInter (privB G v 1) Q) ≤ sumW w Q := by
      have hd : sumW w (setUnion (setInter (privB G v 0) Q) (setInter (privB G v 1) Q)) =
          sumW w (setInter (privB G v 0) Q) + sumW w (setInter (privB G v 1) Q) :=
        sumW_union_disj w (fun u ⟨h1, h2⟩ => by
          simp only [setInter, Bool.and_eq_true] at h1 h2
          exact privB_disj (by decide) u ⟨h1.1, h2.1⟩)
      have hs := sumW_le_of_sub w (A := setUnion (setInter (privB G v 0) Q) (setInter (privB G v 1) Q)) (B := Q)
        (fun u hu => by simp only [setUnion, setInter, Bool.or_eq_true, Bool.and_eq_true] at hu; rcases hu with ⟨_, hq⟩ | ⟨_, hq⟩ <;> exact hq)
      omega
    omega

end BrandtK5
