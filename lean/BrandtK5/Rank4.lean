module
public import BrandtK5.Defs
public import BrandtK5.RW
public import BrandtK5.Rank3
public import BrandtK5.BadIndices

/-!
Sections 3 through 6 of the proof of Brandt's conjecture at clique order 5:
- Minimum exterior neighborhood `z`, red/blue split, maximal triangle-free `S`.
- Two-subset lemma in triangle-free graphs (`two_subsets_lemma`), exact `Nat`-scaled.
- Exclusion of red edges in `B = O \ S` meeting `P` and of triangles in `P`.
- Closure via the weighted rank-3 theorem on `S ∪ H` plus a single vertex `w*`.
- Exported theorems: `brandt_k5_weighted`, `brandt_k5_M3`, `brandt_k5`.
Pure `Init`, zero external dependencies.
-/
@[expose] public section
namespace BrandtK5

section Rank4Helpers

private theorem fin4_covR : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide

private theorem sumW_inter_add_diff {n : Nat} (w : Fin n → Nat) (A B : BSet n) :
    sumW w (setInter A B) + sumW w (setDiff A B) = sumW w A := by
  have hd : sumW w (setUnion (setInter A B) (setDiff A B)) =
      sumW w (setInter A B) + sumW w (setDiff A B) :=
    sumW_union_disj w (fun u ⟨h1, h2⟩ => by
      simp only [setInter, setDiff, Bool.and_eq_true, Bool.not_eq_true'] at h1 h2
      rw [h1.2] at h2; cases h2.2)
  have heq : sumW w (setUnion (setInter A B) (setDiff A B)) = sumW w A :=
    sumW_congr w (fun u => by
      simp only [setUnion, setInter, setDiff]
      cases A u <;> cases B u <;> rfl)
  omega

private theorem sumW_le_union_add {n : Nat} (w : Fin n → Nat) (A B : BSet n) :
    sumW w (setUnion A B) ≤ sumW w A + sumW w B := by
  have h := sumW_union_add_inter w A B
  omega

private theorem sumW_diff_le_compl {n : Nat} (w : Fin n → Nat) (A B : BSet n) :
    sumW w (setDiff A B) ≤ sumW w (setCompl B) :=
  sumW_le_of_sub w (fun u hu => by
    simp only [setDiff, setCompl, Bool.and_eq_true, Bool.not_eq_true'] at hu ⊢
    exact hu.2)

private theorem degIn_add_miss {n : Nat} (G : Rel n) (w : Fin n → Nat) (S : BSet n) (u : Fin n) :
    degIn G w S u + sumW w (setDiff S (nbrB G u)) = sumW w S :=
  sumW_inter_add_diff w S (nbrB G u)

private theorem degIn_le_sumW {n : Nat} (G : Rel n) (w : Fin n → Nat) (S : BSet n) (u : Fin n) :
    degIn G w S u ≤ sumW w S := by
  have := degIn_add_miss G w S u; omega

private theorem degIn_eq_wdeg_of_sub {n : Nat} (G : Rel n) (w : Fin n → Nat) (S : BSet n) (u : Fin n)
    (h : SubB (nbrB G u) S) : degIn G w S u = wdeg G w u :=
  sumW_congr w (fun v => by
    simp only [setInter]
    cases hv : nbrB G u v
    · simp
    · simp [h v hv])

private theorem degIn_add_le_of_edge_tf {n : Nat} {G : Rel n} (w : Fin n → Nat) {S : BSet n}
    (hStf : TriangleFreeOn G (fun x => S x = true))
    {u v : Fin n} (hu : S u = true) (hv : S v = true) (huv : G u v) :
    degIn G w S u + degIn G w S v +
      sumW w (setDiff S (setUnion (nbrB G u) (nbrB G v))) = sumW w S := by
  have hdisj : sumW w (setInter S (setUnion (nbrB G u) (nbrB G v))) =
      degIn G w S u + degIn G w S v := by
    have heq : sumW w (setInter S (setUnion (nbrB G u) (nbrB G v))) =
        sumW w (setUnion (setInter S (nbrB G u)) (setInter S (nbrB G v))) :=
      sumW_congr w (fun x => by
        simp only [setInter, setUnion]
        cases S x <;> cases nbrB G u x <;> cases nbrB G v x <;> rfl)
    rw [heq]
    exact sumW_union_disj w (fun x ⟨h1, h2⟩ => by
      simp only [setInter, nbrB, Bool.and_eq_true, adjB_iff] at h1 h2
      exact hStf u v x hu hv h1.1 huv h1.2 h2.2)
  have hp := sumW_inter_add_diff w S (setUnion (nbrB G u) (nbrB G v))
  omega

private theorem degIn_indep_of_tf {n : Nat} {G : Rel n} {S : BSet n}
    (hStf : TriangleFreeOn G (fun x => S x = true))
    {u : Fin n} (hu : S u = true) :
    IsIndep G (setInter S (nbrB G u)) := by
  intro a b ha hb hab
  simp only [setInter, nbrB, Bool.and_eq_true, adjB_iff] at ha hb
  exact hStf u a b hu ha.1 hb.1 ha.2 hb.2 hab

private theorem sumW_union3_disj {n : Nat} (w : Fin n → Nat) {A B C : BSet n}
    (hAB : ∀ x, ¬ (A x = true ∧ B x = true))
    (hAC : ∀ x, ¬ (A x = true ∧ C x = true))
    (hBC : ∀ x, ¬ (B x = true ∧ C x = true)) :
    sumW w (setUnion (setUnion A B) C) = sumW w A + sumW w B + sumW w C := by
  have h1 := sumW_union_disj w (A := setUnion A B) (B := C) (fun x ⟨h1, h2⟩ => by
    simp only [setUnion, Bool.or_eq_true] at h1
    rcases h1 with hA | hB
    · exact hAC x ⟨hA, h2⟩
    · exact hBC x ⟨hB, h2⟩)
  have h2 := sumW_union_disj w hAB
  omega

private theorem sumW_le_of_cover2 {n : Nat} (w : Fin n → Nat) {T A B : BSet n}
    (hcov : ∀ x, T x = true → A x = true ∨ B x = true) :
    sumW w T ≤ sumW w A + sumW w B := by
  have hsub : SubB T (setUnion A B) := fun x hx => by
    simp only [setUnion, Bool.or_eq_true]; exact hcov x hx
  have h1 := sumW_le_of_sub w hsub
  have h2 := sumW_le_union_add w A B
  omega

private theorem cardB_lt_of_add_one {n : Nat} {S : BSet n} {u : Fin n} (hu : S u = false) :
    cardB S < cardB (setUnion S (singletonB u)) := by
  have hd : sumW (fun _ => 1) (setUnion S (singletonB u)) =
      sumW (fun _ => 1) S + sumW (fun _ => 1) (singletonB u) :=
    sumW_union_disj (fun _ => 1) (fun x ⟨h1, h2⟩ => by
      simp only [singletonB, decide_eq_true_eq] at h2
      rw [h2, hu] at h1; cases h1)
  have hs := sumW_singleton (fun (_ : Fin n) => 1) u
  unfold cardB at *; omega

private theorem exists_max_tf_subset {n : Nat} (G : Rel n) (hs : Simple G)
    (F : BSet n) (hFtf : TriangleFreeOn G (fun x => F x = true)) :
    ∃ S : BSet n, SubB F S ∧ TriangleFreeOn G (fun x => S x = true) ∧
      (∀ u, S u = false → ∃ a b, S a = true ∧ S b = true ∧ G a b ∧ G u a ∧ G u b) := by
  let P : Nat → Prop := fun k =>
    ∃ S : BSet n, SubB F S ∧ TriangleFreeOn G (fun x => S x = true) ∧ cardB S = k
  have hex : ∃ k, P k := ⟨cardB F, F, fun _ h => h, hFtf, rfl⟩
  have hbd : ∀ k, P k → k ≤ n := by
    rintro k ⟨S, _, _, rfl⟩
    have hle := sumW_le_total (fun _ => 1) S
    have ht : totalW (fun (_ : Fin n) => 1) = n := by
      unfold totalW
      have aux : ∀ xs : List (Fin n), (xs.map (fun _ => (1 : Nat))).sum = xs.length := by
        intro xs; induction xs with | nil => simp | cons _ r ih => simp [ih]; omega
      rw [aux, List.length_finRange]
    unfold cardB; omega
  obtain ⟨k, ⟨S, hFS, hStf, hSk⟩, hmax⟩ := exists_max_nat P n hex hbd
  refine ⟨S, hFS, hStf, fun u hu => ?_⟩
  apply Classical.byContradiction; intro hno
  let S' : BSet n := setUnion S (singletonB u)
  have hS'tf : TriangleFreeOn G (fun x => S' x = true) := by
    intro a b c ha hb hc hab hac hbc
    simp only [S', setUnion, singletonB, Bool.or_eq_true, decide_eq_true_eq] at ha hb hc
    rcases ha with ha | rfl <;> rcases hb with hb | rfl <;> rcases hc with hc | rfl
    · exact hStf a b c ha hb hc hab hac hbc
    · exact hno ⟨a, b, ha, hb, hab, hs.2 _ _ hac, hs.2 _ _ hbc⟩
    · exact hno ⟨a, c, ha, hc, hac, hs.2 _ _ hab, hbc⟩
    · exact hs.1 _ hbc
    · exact hno ⟨b, c, hb, hc, hbc, hab, hac⟩
    · exact hs.1 _ hac
    · exact hs.1 _ hab
    · exact hs.1 _ hab
  have hlt := cardB_lt_of_add_one hu
  have hle := hmax (cardB S') ⟨S', fun x hx => by simp [S', setUnion, hFS x hx], hS'tf, rfl⟩
  change cardB (setUnion S (singletonB u)) ≤ k at hle; omega

private theorem exists_min_on_bset {n : Nat} (O : BSet n) (hOne : NonemptyB O)
    (f : Fin n → Nat) :
    ∃ x, O x = true ∧ ∀ y, O y = true → f x ≤ f y := by
  let P : Nat → Prop := fun m => ∃ x, O x = true ∧ f x = m
  obtain ⟨x0, hx0⟩ := hOne
  obtain ⟨m, ⟨x, hx, hfx⟩, hmin⟩ := exists_min_nat P ⟨f x0, x0, hx0, rfl⟩
  exact ⟨x, hx, fun y hy => by rw [hfx]; exact hmin (f y) ⟨y, hy, rfl⟩⟩

private theorem tf_lt_of_hyp {n : Nat} {G : Rel n} {w : Fin n → Nat} {M : Nat}
    (h : Hyp G w M) {S : BSet n} (hStf : TriangleFreeOn G (fun x => S x = true)) :
    sumW w S < 6 * M := by
  by_cases hne : NonemptyB S
  · obtain ⟨s0, hs0⟩ := hne
    have hws_pos : 0 < totalW (restrictW w S) := by
      rw [totalW_restrictW]; exact sumW_pos_of_mem w hs0 (h.2.2.2.2.1 s0)
    have htf_r : ∀ a b c, 0 < restrictW w S a → 0 < restrictW w S b → 0 < restrictW w S c →
        G a b → G a c → G b c → False := by
      intro a b c ha hb hc hab hac hbc
      have hSa : S a = true := by unfold restrictW at ha; cases hh : S a <;> simp [hh] at ha ⊢
      have hSb : S b = true := by unfold restrictW at hb; cases hh : S b <;> simp [hh] at hb ⊢
      have hSc : S c = true := by unfold restrictW at hc; cases hh : S c <;> simp [hh] at hc ⊢
      exact hStf a b c hSa hSb hSc hab hac hbc
    obtain ⟨X, Y, ⟨⟨hXp, hYp, hXne, hYne, hnoE⟩, _⟩, hsc⟩ :=
      tf_eligible_pair G h.1 (restrictW w S) hws_pos htf_r
    have hXsub : ∀ v, X v = true → S v = true := fun v hv => by
      have hp := hXp v hv; unfold restrictW at hp; cases hh : S v <;> simp [hh] at hp ⊢
    have hYsub : ∀ v, Y v = true → S v = true := fun v hv => by
      have hp := hYp v hv; unfold restrictW at hp; cases hh : S v <;> simp [hh] at hp ⊢
    have hE : Eligible G w X Y :=
      ⟨fun v _ => h.2.2.2.2.1 v, fun v _ => h.2.2.2.2.1 v, hXne, hYne, hnoE⟩
    have hlt := h.2.2.2.2.2 X Y hE
    rw [sumW_restrictW, sumW_restrictW, totalW_restrictW] at hsc
    have hXe : sumW w (setInter S X) = sumW w X :=
      sumW_congr w (fun v => by
        simp only [setInter]
        cases hv : X v
        · simp
        · rw [hXsub v hv]; rfl)
    have hYe : sumW w (setInter S Y) = sumW w Y :=
      sumW_congr w (fun v => by
        simp only [setInter]
        cases hv : Y v
        · simp
        · rw [hYsub v hv]; rfl)
    omega
  · have h0 : sumW w S = 0 := (sumW_eq_zero_iff w S).mpr (fun v hv => False.elim (hne ⟨v, hv⟩))
    have := h.2.2.1; omega

private theorem k4_lt_of_hyp {n : Nat} {G : Rel n} {w : Fin n → Nat} {M : Nat}
    (h : Hyp G w M) {S : BSet n} (hSk4 : K4FreeOn G (fun x => S x = true)) :
    sumW w S < 9 * M := by
  by_cases hne : NonemptyB S
  · obtain ⟨s0, hs0⟩ := hne
    have hws_pos : 0 < totalW (restrictW w S) := by
      rw [totalW_restrictW]; exact sumW_pos_of_mem w hs0 (h.2.2.2.2.1 s0)
    have hk4_r : ∀ a b c d, 0 < restrictW w S a → 0 < restrictW w S b →
        0 < restrictW w S c → 0 < restrictW w S d →
        G a b → G a c → G a d → G b c → G b d → G c d → False := by
      intro a b c d ha hb hc hd h1 h2 h3 h4 h5 h6
      have hSa : S a = true := by unfold restrictW at ha; cases hh : S a <;> simp [hh] at ha ⊢
      have hSb : S b = true := by unfold restrictW at hb; cases hh : S b <;> simp [hh] at hb ⊢
      have hSc : S c = true := by unfold restrictW at hc; cases hh : S c <;> simp [hh] at hc ⊢
      have hSd : S d = true := by unfold restrictW at hd; cases hh : S d <;> simp [hh] at hd ⊢
      exact hSk4 a b c d hSa hSb hSc hSd h1 h2 h3 h4 h5 h6
    obtain ⟨X, Y, ⟨hXp, hYp, hXne, hYne, hnoE⟩, hsc⟩ :=
      rank3_weighted G h.1 (restrictW w S) hws_pos hk4_r
    have hXsub : ∀ v, X v = true → S v = true := fun v hv => by
      have hp := hXp v hv; unfold restrictW at hp; cases hh : S v <;> simp [hh] at hp ⊢
    have hYsub : ∀ v, Y v = true → S v = true := fun v hv => by
      have hp := hYp v hv; unfold restrictW at hp; cases hh : S v <;> simp [hh] at hp ⊢
    have hE : Eligible G w X Y :=
      ⟨fun v _ => h.2.2.2.2.1 v, fun v _ => h.2.2.2.2.1 v, hXne, hYne, hnoE⟩
    have hlt := h.2.2.2.2.2 X Y hE
    rw [sumW_restrictW, sumW_restrictW, totalW_restrictW] at hsc
    have hXe : sumW w (setInter S X) = sumW w X :=
      sumW_congr w (fun v => by
        simp only [setInter]
        cases hv : X v
        · simp
        · rw [hXsub v hv]; rfl)
    have hYe : sumW w (setInter S Y) = sumW w Y :=
      sumW_congr w (fun v => by
        simp only [setInter]
        cases hv : Y v
        · simp
        · rw [hYsub v hv]; rfl)
    omega
  · have h0 : sumW w S = 0 := (sumW_eq_zero_iff w S).mpr (fun v hv => False.elim (hne ⟨v, hv⟩))
    have := h.2.2.1; omega

/-! Section 4: Two subsets of a triangle-free graph (exact `Nat`, scaled by 3). -/
private theorem two_subsets_lemma {n : Nat} {G : Rel n} {w : Fin n → Nat} {a : Nat}
    (hs : Simple G) (_hwp : ∀ x, 0 < w x)
    (hImax : ∀ I : BSet n, IsIndep G I → sumW w I ≤ a)
    {S : BSet n} (hStf : TriangleFreeOn G (fun u => S u = true))
    (hs_gt : 2 * a < sumW w S)
    (hdeg : ∀ u, S u = true → 2 * a < 3 * degIn G w S u)
    {U1 U2 : BSet n} (hU1S : SubB U1 S) (hU2S : SubB U2 S)
    (hl1 : 3 * sumW w (setDiff S U1) < 2 * a)
    (hl2 : sumW w (setDiff S U2) < a)
    (hAind : IsIndep G (setInter U1 U2))
    {F1 F2 : Nat}
    (hg1 : ∀ u v, U1 u = true → U1 v = true → G u v →
      3 * (sumW w S - degIn G w S u - degIn G w S v) < F1)
    (hg2 : ∀ u v, U2 u = true → U2 v = true → G u v →
      3 * (sumW w S - degIn G w S u - degIn G w S v) < F2) :
    3 * sumW w (setInter U1 U2) ≤ 3 * sumW w (setDiff S (setUnion U1 U2)) + a + F1 + F2 := by
  apply Classical.byContradiction; intro hnot
  let s := sumW w S
  let A : BSet n := setInter U1 U2
  let D : BSet n := setDiff S (setUnion U1 U2)
  let F := F1 + F2
  have hrev : 3 * sumW w D + a + F < 3 * sumW w A := by
    change ¬ (3 * sumW w A ≤ 3 * sumW w D + a + F1 + F2) at hnot; omega
  have hA_le : sumW w A ≤ a := hImax A hAind
  have hF_lt : F < 2 * a := by omega
  have hU1_part := sumW_inter_add_diff w S U1
  have hU2_part := sumW_inter_add_diff w S U2
  have hU1_eq : sumW w (setInter S U1) = sumW w U1 :=
    sumW_congr w (fun x => by
      simp only [setInter]
      cases hx : U1 x
      · simp
      · rw [hU1S x hx]; rfl)
  have hU2_eq : sumW w (setInter S U2) = sumW w U2 :=
    sumW_congr w (fun x => by
      simp only [setInter]
      cases hx : U2 x
      · simp
      · rw [hU2S x hx]; rfl)
  have hU1_edge : ∃ u v, U1 u = true ∧ U1 v = true ∧ G u v := by
    apply Classical.byContradiction; intro hno
    have hle := hImax U1 (fun u v hu hv huv => hno ⟨u, v, hu, hv, huv⟩)
    omega
  have hU2_edge : ∃ u v, U2 u = true ∧ U2 v = true ∧ G u v := by
    apply Classical.byContradiction; intro hno
    have hle := hImax U2 (fun u v hu hv huv => hno ⟨u, v, hu, hv, huv⟩)
    omega
  have hF1_pos : 0 < F1 := by obtain ⟨u, v, hu, hv, huv⟩ := hU1_edge; have := hg1 u v hu hv huv; omega
  have hF2_pos : 0 < F2 := by obtain ⟨u, v, hu, hv, huv⟩ := hU2_edge; have := hg2 u v hu hv huv; omega
  have hA_sub_U1 : SubB A U1 := fun x hx => by simp [A, setInter] at hx; exact hx.1
  have hA_sub_U2 : SubB A U2 := fun x hx => by simp [A, setInter] at hx; exact hx.2
  have hA_sub_S : SubB A S := fun x hx => hU1S x (hA_sub_U1 x hx)
  -- Helper: weight of S \ (N(u) ∪ N(v)) is bounded by gap
  have hgap_bound : ∀ {u v : Fin n} {T : BSet n},
      S u = true → S v = true → G u v →
      (∀ x, T x = true → S x = true ∧ ¬ G u x ∧ ¬ G v x) →
      sumW w T ≤ s - degIn G w S u - degIn G w S v := by
    intro u v T hu hv huv hT
    have hsub : SubB T (setDiff S (setUnion (nbrB G u) (nbrB G v))) := fun x hx => by
      obtain ⟨hSx, hnu, hnv⟩ := hT x hx
      simp only [setDiff, setUnion, nbrB, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, adjB_false_iff]
      exact ⟨hSx, hnu, hnv⟩
    have h1 := sumW_le_of_sub w hsub
    have h2 := degIn_add_le_of_edge_tf w hStf hu hv huv
    change sumW w T ≤ sumW w S - degIn G w S u - degIn G w S v; omega
  let B1 : BSet n := setInter U1 (nbrsB G A)
  let B2 : BSet n := setInter U2 (nbrsB G A)
  let B : BSet n := setUnion B1 B2
  have hB1S : SubB B1 S := fun x hx => hU1S x (by simp [B1, setInter] at hx; exact hx.1)
  have hB2S : SubB B2 S := fun x hx => hU2S x (by simp [B2, setInter] at hx; exact hx.1)
  have hBS : SubB B S := fun x hx => by
    simp only [B, setUnion, Bool.or_eq_true] at hx
    rcases hx with h | h; exact hB1S x h; exact hB2S x h
  -- Both B1 and B2 are nonempty
  have hB1_ne : NonemptyB B1 := by
    obtain ⟨u, v, hu, hv, huv⟩ := hU1_edge
    apply Classical.byContradiction; intro hno
    have hmiss : ∀ x, A x = true → S x = true ∧ ¬ G u x ∧ ¬ G v x := fun x hx =>
      ⟨hA_sub_S x hx,
       fun hux => hno ⟨u, by simp only [B1, setInter, Bool.and_eq_true]; exact ⟨hu, (mem_nbrsB_iff G A u).mpr ⟨x, hx, hs.2 _ _ hux⟩⟩⟩,
       fun hvx => hno ⟨v, by simp only [B1, setInter, Bool.and_eq_true]; exact ⟨hv, (mem_nbrsB_iff G A v).mpr ⟨x, hx, hs.2 _ _ hvx⟩⟩⟩⟩
    have h1 := hgap_bound (hU1S u hu) (hU1S v hv) huv hmiss
    have h2 := hg1 u v hu hv huv
    omega
  have hB2_ne : NonemptyB B2 := by
    obtain ⟨u, v, hu, hv, huv⟩ := hU2_edge
    apply Classical.byContradiction; intro hno
    have hmiss : ∀ x, A x = true → S x = true ∧ ¬ G u x ∧ ¬ G v x := fun x hx =>
      ⟨hA_sub_S x hx,
       fun hux => hno ⟨u, by simp only [B2, setInter, Bool.and_eq_true]; exact ⟨hu, (mem_nbrsB_iff G A u).mpr ⟨x, hx, hs.2 _ _ hux⟩⟩⟩,
       fun hvx => hno ⟨v, by simp only [B2, setInter, Bool.and_eq_true]; exact ⟨hv, (mem_nbrsB_iff G A v).mpr ⟨x, hx, hs.2 _ _ hvx⟩⟩⟩⟩
    have h1 := hgap_bound (hU2S u hu) (hU2S v hv) huv hmiss
    have h2 := hg2 u v hu hv huv
    change sumW w A ≤ sumW w S - degIn G w S u - degIn G w S v at h1
    omega
  -- Misses in A for b ∈ B1 or b ∈ B2
  have hmissA1 : ∀ b, B1 b = true → 3 * sumW w (setDiff A (nbrB G b)) < F1 := fun b hb => by
    simp only [B1, setInter, Bool.and_eq_true] at hb
    obtain ⟨u, huA, hub⟩ := (mem_nbrsB_iff G A b).mp hb.2
    have h1 := hgap_bound (hA_sub_S u huA) (hU1S b hb.1) hub (fun x hx => by
      change (A x && !nbrB G b x) = true at hx
      rw [Bool.and_eq_true, Bool.not_eq_true'] at hx
      exact ⟨hA_sub_S x hx.1, hAind u x huA hx.1, (adjB_false_iff G b x).mp hx.2⟩)
    have h2 := hg1 u b (hA_sub_U1 u huA) hb.1 hub
    change sumW w (setDiff A (nbrB G b)) ≤ sumW w S - degIn G w S u - degIn G w S b at h1
    omega
  have hmissA2 : ∀ b, B2 b = true → 3 * sumW w (setDiff A (nbrB G b)) < F2 := fun b hb => by
    simp only [B2, setInter, Bool.and_eq_true] at hb
    obtain ⟨u, huA, hub⟩ := (mem_nbrsB_iff G A b).mp hb.2
    have h1 := hgap_bound (hA_sub_S u huA) (hU2S b hb.1) hub (fun x hx => by
      change (A x && !nbrB G b x) = true at hx
      rw [Bool.and_eq_true, Bool.not_eq_true'] at hx
      exact ⟨hA_sub_S x hx.1, hAind u x huA hx.1, (adjB_false_iff G b x).mp hx.2⟩)
    have h2 := hg2 u b (hA_sub_U2 u huA) hb.1 hub
    change sumW w (setDiff A (nbrB G b)) ≤ sumW w S - degIn G w S u - degIn G w S b at h1
    omega
  -- Cross pairs in B1, B2 share a neighbor in A
  have hcross : ∀ b1 b2, B1 b1 = true → B2 b2 = true → ∃ u, A u = true ∧ G u b1 ∧ G u b2 := by
    intro b1 b2 hb1 hb2
    have h1 := hmissA1 b1 hb1
    have h2 := hmissA2 b2 hb2
    apply Classical.byContradiction; intro hno
    have hcov : ∀ x, A x = true → setDiff A (nbrB G b1) x = true ∨ setDiff A (nbrB G b2) x = true := by
      intro x hx
      by_cases h1x : G b1 x
      · right; simp [setDiff, nbrB, adjB_false_iff, hx]
        exact fun h2x => hno ⟨x, hx, hs.2 _ _ h1x, hs.2 _ _ h2x⟩
      · left; simp [setDiff, nbrB, adjB_false_iff, hx, h1x]
    have hle := sumW_le_of_cover2 w hcov
    omega
  -- Helper: no edge inside B_i given nonempty B_j with cross-common-neighbor in A
  have hno_edge_B : ∀ {U_i U_j : BSet n} {B_i B_j : BSet n} {Fi Fj : Nat},
      SubB U_i S → SubB U_j S → SubB A U_i → SubB A U_j →
      B_i = setInter U_i (nbrsB G A) → B_j = setInter U_j (nbrsB G A) →
      (∀ u v, U_i u = true → U_i v = true → G u v → 3 * (s - degIn G w S u - degIn G w S v) < Fi) →
      (∀ u v, U_j u = true → U_j v = true → G u v → 3 * (s - degIn G w S u - degIn G w S v) < Fj) →
      Fi + Fj = F →
      NonemptyB B_j →
      (∀ x y, B_i x = true → B_j y = true → ∃ u, A u = true ∧ G u x ∧ G u y) →
      IsIndep G B_i := by
    intro Ui Uj Bi Bj Fi Fj hUiS hUjS hAUi hAUj hBi hBj hgi hgj hFsum ⟨t, ht⟩ hcr v b hv hb hvb
    obtain ⟨u, huA, huv, hut⟩ := hcr v t hv ht
    obtain ⟨w0, hw0A, hw0b, hw0t⟩ := hcr b t hb ht
    have hvUi : Ui v = true := by rw [hBi] at hv; simp [setInter] at hv; exact hv.1
    have hbUi : Ui b = true := by rw [hBi] at hb; simp [setInter] at hb; exact hb.1
    have htUj : Uj t = true := by rw [hBj] at ht; simp [setInter] at ht; exact ht.1
    have hvS : S v = true := hUiS v hvUi
    have hbS : S b = true := hUiS b hbUi
    have htS : S t = true := hUjS t htUj
    have huS : S u = true := hA_sub_S u huA
    have hw0S : S w0 = true := hA_sub_S w0 hw0A
    have hcov : ∀ y, setInter S (nbrB G v) y = true →
        setDiff S (setUnion (nbrB G u) (nbrB G t)) y = true ∨
        setDiff S (setUnion (nbrB G w0) (nbrB G b)) y = true := by
      intro y hy
      simp only [setInter, nbrB, Bool.and_eq_true, adjB_iff] at hy
      have hnuy : ¬ G u y := fun h => hStf v u y hvS huS hy.1 (hs.2 _ _ huv) hy.2 h
      have hnby : ¬ G b y := fun h => hStf v b y hvS hbS hy.1 hvb hy.2 h
      by_cases hty : G t y
      · right
        have hnw0y : ¬ G w0 y := fun h => hStf t w0 y htS hw0S hy.1 (hs.2 _ _ hw0t) hty h
        simp [setDiff, setUnion, nbrB, adjB_false_iff, hy.1, hnw0y, hnby]
      · left
        simp [setDiff, setUnion, nbrB, adjB_false_iff, hy.1, hnuy, hty]
    have hle := sumW_le_of_cover2 w hcov
    have hg_ut := hgap_bound huS htS hut (fun y hy => by
      change (S y && !(nbrB G u y || nbrB G t y)) = true at hy
      rw [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at hy
      exact ⟨hy.1, (adjB_false_iff G u y).mp hy.2.1, (adjB_false_iff G t y).mp hy.2.2⟩)
    have hg_wb := hgap_bound hw0S hbS hw0b (fun y hy => by
      change (S y && !(nbrB G w0 y || nbrB G b y)) = true at hy
      rw [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at hy
      exact ⟨hy.1, (adjB_false_iff G w0 y).mp hy.2.1, (adjB_false_iff G b y).mp hy.2.2⟩)
    have h1 := hgj u t (hAUj u huA) htUj hut
    have h2 := hgi w0 b (hAUi w0 hw0A) hbUi hw0b
    have hdv := hdeg v hvS
    change sumW w (setInter S (nbrB G v)) ≤ sumW w (setDiff S (setUnion (nbrB G u) (nbrB G t))) +
      sumW w (setDiff S (setUnion (nbrB G w0) (nbrB G b))) at hle
    have hgu' : sumW w (setDiff S (setUnion (nbrB G u) (nbrB G t))) ≤ sumW w S - degIn G w S u - degIn G w S t := by
      have := degIn_add_le_of_edge_tf w hStf huS htS hut; omega
    have hgw' : sumW w (setDiff S (setUnion (nbrB G w0) (nbrB G b))) ≤ sumW w S - degIn G w S w0 - degIn G w S b := by
      have := degIn_add_le_of_edge_tf w hStf hw0S hbS hw0b; omega
    have : degIn G w S v = sumW w (setInter S (nbrB G v)) := rfl
    change 3 * (sumW w S - degIn G w S u - degIn G w S t) < Fj at h1
    change 3 * (sumW w S - degIn G w S w0 - degIn G w S b) < Fi at h2
    omega
  have hB1_ind : IsIndep G B1 :=
    hno_edge_B hU1S hU2S hA_sub_U1 hA_sub_U2 rfl rfl hg1 hg2 rfl hB2_ne hcross
  have hB2_ind : IsIndep G B2 :=
    hno_edge_B hU2S hU1S hA_sub_U2 hA_sub_U1 rfl rfl hg2 hg1 (Nat.add_comm _ _) hB1_ne
      (fun x y hx hy => let ⟨u, hu, h1, h2⟩ := hcross y x hy hx; ⟨u, hu, h2, h1⟩)
  have hBind : IsIndep G B := fun x y hx hy hxy => by
    simp only [B, setUnion, Bool.or_eq_true] at hx hy
    rcases hx with hx1 | hx2 <;> rcases hy with hy1 | hy2
    · exact hB1_ind x y hx1 hy1 hxy
    · obtain ⟨u, huA, h1, h2⟩ := hcross x y hx1 hy2
      exact hStf u x y (hA_sub_S u huA) (hB1S x hx1) (hB2S y hy2) h1 h2 hxy
    · obtain ⟨u, huA, h1, h2⟩ := hcross y x hy1 hx2
      exact hStf u y x (hA_sub_S u huA) (hB1S y hy1) (hB2S x hx2) h1 h2 (hs.2 _ _ hxy)
    · exact hB2_ind x y hx2 hy2 hxy
  -- Every vertex of U1 has a neighbor in U1 (and every vertex of A has a neighbor in B1)
  have hU1_deg : ∀ u, U1 u = true → ∃ v, U1 v = true ∧ G u v := fun u hu => by
    have hdu := hdeg u (hU1S u hu)
    apply Classical.byContradiction; intro hno
    have hsub : SubB (setInter S (nbrB G u)) (setDiff S U1) := fun v hv => by
      simp only [setInter, nbrB, Bool.and_eq_true, adjB_iff] at hv
      have hnv : U1 v = false := by cases hh : U1 v; rfl; exact False.elim (hno ⟨v, hh, hv.2⟩)
      simp [setDiff, hv.1, hnv]
    have hle := sumW_le_of_sub w hsub
    change degIn G w S u ≤ sumW w (setDiff S U1) at hle; omega
  -- Define partition X = S ∩ N(A), Y = S ∩ N(B)
  let X : BSet n := setInter S (nbrsB G A)
  let Y : BSet n := setInter S (nbrsB G B)
  have hB_sub_X : SubB B X := fun x hx => by
    simp only [X, setInter, Bool.and_eq_true]; refine ⟨hBS x hx, ?_⟩
    simp only [B, setUnion, B1, B2, setInter, Bool.or_eq_true, Bool.and_eq_true] at hx
    rcases hx with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h
  have hA_sub_Y : SubB A Y := fun u hu => by
    obtain ⟨b, hb1, hub⟩ := hU1_deg u (hA_sub_U1 u hu)
    have hbB1 : B1 b = true := by
      simp only [B1, setInter, Bool.and_eq_true]
      exact ⟨hb1, (mem_nbrsB_iff G A b).mpr ⟨u, hu, hub⟩⟩
    simp only [Y, setInter, Bool.and_eq_true]
    exact ⟨hA_sub_S u hu, (mem_nbrsB_iff G B u).mpr ⟨b, by simp [B, setUnion, hbB1], hs.2 _ _ hub⟩⟩
  -- Equation (9): for every v ∈ S, 3 * (d_A(v) + d_B(v)) > F
  have h9 : ∀ v, S v = true → F < 3 * (degIn G w A v + degIn G w B v) := fun v hv => by
    let R : BSet n := setDiff (setDiff (setInter S (nbrB G v)) (setUnion A B)) D
    have hRind : IsIndep G (setUnion R A) := by
      intro x y hx hy hxy
      simp only [setUnion, Bool.or_eq_true] at hx hy
      rcases hx with hxR | hxA <;> rcases hy with hyR | hyA
      · have h1 : setInter S (nbrB G v) x = true := by simp [R, setDiff] at hxR; exact hxR.1.1
        have h2 : setInter S (nbrB G v) y = true := by simp [R, setDiff] at hyR; exact hyR.1.1
        exact degIn_indep_of_tf hStf hv x y h1 h2 hxy
      · simp only [R, setDiff, setUnion, Bool.and_eq_true, Bool.not_eq_true'] at hxR
        have hxS : S x = true := (by simp [setInter] at hxR; exact hxR.1.1.1)
        have hnotU : (U1 x || U2 x) = true := by
          cases hu12 : (U1 x || U2 x)
          · exfalso; have : D x = true := by simp [D, setDiff, setUnion, hxS, hu12]
            rw [this] at hxR; exact Bool.noConfusion hxR.2
          · rfl
        have hnbr : nbrsB G A x = true := (mem_nbrsB_iff G A x).mpr ⟨y, hyA, hs.2 _ _ hxy⟩
        have hxB : B x = true := by
          simp only [B, B1, B2, setUnion, setInter, Bool.or_eq_true, Bool.and_eq_true]
          simp only [Bool.or_eq_true] at hnotU
          rcases hnotU with h1 | h2
          · left; exact ⟨h1, hnbr⟩
          · right; exact ⟨h2, hnbr⟩
        have hnb : ¬ (A x = true ∨ B x = true) := by
          intro h; rcases h with hA | hB
          · simp [hA] at hxR
          · simp [hB] at hxR
        exact hnb (Or.inr hxB)
      · simp only [R, setDiff, setUnion, Bool.and_eq_true, Bool.not_eq_true'] at hyR
        have hyS : S y = true := (by simp [setInter] at hyR; exact hyR.1.1.1)
        have hnotU : (U1 y || U2 y) = true := by
          cases hu12 : (U1 y || U2 y)
          · exfalso; have : D y = true := by simp [D, setDiff, setUnion, hyS, hu12]
            rw [this] at hyR; exact Bool.noConfusion hyR.2
          · rfl
        have hnbr : nbrsB G A y = true := (mem_nbrsB_iff G A y).mpr ⟨x, hxA, hxy⟩
        have hyB : B y = true := by
          simp only [B, B1, B2, setUnion, setInter, Bool.or_eq_true, Bool.and_eq_true]
          simp only [Bool.or_eq_true] at hnotU
          rcases hnotU with h1 | h2
          · left; exact ⟨h1, hnbr⟩
          · right; exact ⟨h2, hnbr⟩
        have hnb : ¬ (A y = true ∨ B y = true) := by
          intro h; rcases h with hA | hB
          · simp [hA] at hyR
          · simp [hB] at hyR
        exact hnb (Or.inr hyB)
      · exact hAind x y hxA hyA hxy
    have hdisj_RA : ∀ x, ¬ (R x = true ∧ A x = true) := fun x ⟨h1, h2⟩ => by
      simp [R, setDiff, setUnion, h2] at h1
    have hle_a := hImax (setUnion R A) hRind
    rw [sumW_union_disj w hdisj_RA] at hle_a
    have hcov : ∀ x, setInter S (nbrB G v) x = true →
        R x = true ∨ setInter A (nbrB G v) x = true ∨ setInter B (nbrB G v) x = true ∨ D x = true := by
      intro x hx
      by_cases hA : A x = true
      · exact Or.inr (Or.inl (by simp [setInter, hA, (by simp [setInter] at hx; exact hx.2)]))
      · by_cases hB : B x = true
        · exact Or.inr (Or.inr (Or.inl (by simp [setInter, hB, (by simp [setInter] at hx; exact hx.2)])))
        · by_cases hD : D x = true
          · exact Or.inr (Or.inr (Or.inr hD))
          · left
            have hAf : A x = false := by cases hh : A x <;> simp_all
            have hBf : B x = false := by cases hh : B x <;> simp_all
            have hDf : D x = false := by cases hh : D x <;> simp_all
            simp [R, setDiff, setUnion, hx, hAf, hBf, hDf]
    have hsub_u : SubB (setInter S (nbrB G v)) (setUnion (setUnion R (setInter A (nbrB G v))) (setUnion (setInter B (nbrB G v)) D)) := by
      intro x hx; simp only [setUnion, Bool.or_eq_true]
      rcases hcov x hx with h | h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have hle_cov := sumW_le_of_sub w hsub_u
    have hu1 := sumW_le_union_add w (setUnion R (setInter A (nbrB G v))) (setUnion (setInter B (nbrB G v)) D)
    have hu2 := sumW_le_union_add w R (setInter A (nbrB G v))
    have hu3 := sumW_le_union_add w (setInter B (nbrB G v)) D
    have hdv := hdeg v hv
    change degIn G w S v ≤ _ at hle_cov
    change 3 * (sumW w (setInter A (nbrB G v)) + sumW w (setInter B (nbrB G v))) > F
    omega
  -- X and Y are disjoint
  have hXY_disj : ∀ v, ¬ (X v = true ∧ Y v = true) := fun v ⟨hvX, hvY⟩ => by
    have hvS : S v = true := by simp [X, setInter] at hvX; exact hvX.1
    obtain ⟨u0, hu0A, hvu0⟩ := (mem_nbrsB_iff G A v).mp (by simp [X, setInter] at hvX; exact hvX.2)
    obtain ⟨b0, hb0B, hvb0⟩ := (mem_nbrsB_iff G B v).mp (by simp [Y, setInter] at hvY; exact hvY.2)
    have hvu0' : G v u0 := hs.2 _ _ hvu0
    have hvb0' : G v b0 := hs.2 _ _ hvb0
    have hobs1_1 : ∀ b, B1 b = true → G v b → 3 * degIn G w A v < F1 := fun b hb hvb => by
      have hsub : SubB (setInter A (nbrB G v)) (setDiff A (nbrB G b)) := fun x hx => by
        simp only [setInter, nbrB, Bool.and_eq_true, adjB_iff] at hx
        have hnbx : ¬ G b x := fun h => hStf v b x hvS (hB1S b hb) (hA_sub_S x hx.1) hvb hx.2 h
        simp [setDiff, nbrB, adjB_false_iff, hx.1, hnbx]
      have := sumW_le_of_sub w hsub; have := hmissA1 b hb; unfold degIn; omega
    have hobs1_2 : ∀ b, B2 b = true → G v b → 3 * degIn G w A v < F2 := fun b hb hvb => by
      have hsub : SubB (setInter A (nbrB G v)) (setDiff A (nbrB G b)) := fun x hx => by
        simp only [setInter, nbrB, Bool.and_eq_true, adjB_iff] at hx
        have hnbx : ¬ G b x := fun h => hStf v b x hvS (hB2S b hb) (hA_sub_S x hx.1) hvb hx.2 h
        simp [setDiff, nbrB, adjB_false_iff, hx.1, hnbx]
      have := sumW_le_of_sub w hsub; have := hmissA2 b hb; unfold degIn; omega
    have hobs2_1 : ∀ u, A u = true → G v u → ∀ b, B1 b = true → G u b → 3 * degIn G w B v < F1 :=
      fun u hu hvu b hb hub => by
        have h1 := hgap_bound (hA_sub_S u hu) (hB1S b hb) hub (fun x hx => by
          change (B x && nbrB G v x) = true at hx
          rw [Bool.and_eq_true] at hx
          exact ⟨hBS x hx.1,
            fun hux => hStf v u x hvS (hA_sub_S u hu) (hBS x hx.1) hvu ((adjB_iff G v x).mp hx.2) hux,
            hBind b x (by simp [B, setUnion, hb]) hx.1⟩)
        have h2 := hg1 u b (hA_sub_U1 u hu) (by simp [B1, setInter] at hb; exact hb.1) hub
        change sumW w (setInter B (nbrB G v)) ≤ sumW w S - degIn G w S u - degIn G w S b at h1
        unfold degIn; omega
    have hobs2_2 : ∀ u, A u = true → G v u → ∀ b, B2 b = true → G u b → 3 * degIn G w B v < F2 :=
      fun u hu hvu b hb hub => by
        have h1 := hgap_bound (hA_sub_S u hu) (hB2S b hb) hub (fun x hx => by
          change (B x && nbrB G v x) = true at hx
          rw [Bool.and_eq_true] at hx
          exact ⟨hBS x hx.1,
            fun hux => hStf v u x hvS (hA_sub_S u hu) (hBS x hx.1) hvu ((adjB_iff G v x).mp hx.2) hux,
            hBind b x (by simp [B, setUnion, hb]) hx.1⟩)
        have h2 := hg2 u b (hA_sub_U2 u hu) (by simp [B2, setInter] at hb; exact hb.1) hub
        change sumW w (setInter B (nbrB G v)) ≤ sumW w S - degIn G w S u - degIn G w S b at h1
        unfold degIn; omega
    have h9v := h9 v hvS
    obtain ⟨w1, hw1U, hu0w1⟩ := hU1_deg u0 (hA_sub_U1 u0 hu0A)
    have hw1B1 : B1 w1 = true := by
      simp only [B1, setInter, Bool.and_eq_true]
      exact ⟨hw1U, (mem_nbrsB_iff G A w1).mpr ⟨u0, hu0A, hu0w1⟩⟩
    have hdB_1 : 3 * degIn G w B v < F1 := hobs2_1 u0 hu0A hvu0' w1 hw1B1 hu0w1
    have hno_B2v : ∀ b, B2 b = true → ¬ G v b := fun b hb hvb => by
      have := hobs1_2 b hb hvb; omega
    have hb0B1 : B1 b0 = true := by
      simp only [B, setUnion, Bool.or_eq_true] at hb0B
      rcases hb0B with h1 | h2; exact h1; exact False.elim (hno_B2v b0 h2 hvb0')
    have hdA_1 : 3 * degIn G w A v < F1 := hobs1_1 b0 hb0B1 hvb0'
    obtain ⟨b2, hb2⟩ := hB2_ne
    have hsub_A : SubB (setInter A (nbrB G v)) (setDiff A (nbrB G b2)) := fun u hu => by
      simp only [setInter, nbrB, Bool.and_eq_true, adjB_iff] at hu
      have hnb2u : ¬ G b2 u := fun h => by
        have := hobs2_2 u hu.1 hu.2 b2 hb2 (hs.2 _ _ h); omega
      simp [setDiff, nbrB, adjB_false_iff, hu.1, hnb2u]
    have hle := sumW_le_of_sub w hsub_A
    have := hmissA2 b2 hb2
    unfold degIn at *; omega
  -- X and Y cover S
  have hXY_cov : ∀ v, S v = true → X v = true ∨ Y v = true := fun v hv => by
    have h9v := h9 v hv
    by_cases hA : 0 < degIn G w A v
    · obtain ⟨u, hu, _⟩ := exists_mem_pos_of_sumW_pos w hA
      simp only [setInter, nbrB, Bool.and_eq_true, adjB_iff] at hu
      exact Or.inl (by simp only [X, setInter, Bool.and_eq_true]; exact ⟨hv, (mem_nbrsB_iff G A v).mpr ⟨u, hu.1, hs.2 _ _ hu.2⟩⟩)
    · have hB : 0 < degIn G w B v := by omega
      obtain ⟨b, hb, _⟩ := exists_mem_pos_of_sumW_pos w hB
      simp only [setInter, nbrB, Bool.and_eq_true, adjB_iff] at hb
      exact Or.inr (by simp only [Y, setInter, Bool.and_eq_true]; exact ⟨hv, (mem_nbrsB_iff G B v).mpr ⟨b, hb.1, hs.2 _ _ hb.2⟩⟩)
  have hXY_sum : sumW w X + sumW w Y = s := by
    have hd := sumW_union_disj w hXY_disj
    have heq : sumW w (setUnion X Y) = sumW w S :=
      sumW_congr w (fun v => by
        simp only [setUnion]
        cases hSv : S v
        · have hX0 : X v = false := by simp [X, setInter, hSv]
          have hY0 : Y v = false := by simp [Y, setInter, hSv]
          simp [hX0, hY0]
        · rcases hXY_cov v hSv with h1 | h2
          · simp [h1]
          · simp [h2])
    omega
  -- Edges inside X have both endpoints in D
  have hX_edge_D : ∀ u v, X u = true → X v = true → G u v → D u = true := fun u v hu hv huv => by
    have huS : S u = true := by simp [X, setInter] at hu; exact hu.1
    have hvS : S v = true := by simp [X, setInter] at hv; exact hv.1
    have hnuB : B u = false := by
      cases hh : B u
      · rfl
      · have hvY : Y v = true := by
          simp only [Y, setInter, Bool.and_eq_true]
          exact ⟨hvS, (mem_nbrsB_iff G B v).mpr ⟨u, hh, huv⟩⟩
        exact False.elim (hXY_disj v ⟨hv, hvY⟩)
    have hnu1 : U1 u = false := by
      cases hh : U1 u
      · rfl
      · have : B1 u = true := by simp [B1, setInter, hh, (by simp [X, setInter] at hu; exact hu.2)]
        have : B u = true := by simp [B, setUnion, this]
        rw [hnuB] at this; cases this
    have hnu2 : U2 u = false := by
      cases hh : U2 u
      · rfl
      · have : B2 u = true := by simp [B2, setInter, hh, (by simp [X, setInter] at hu; exact hu.2)]
        have : B u = true := by simp [B, setUnion, this]
        rw [hnuB] at this; cases this
    simp [D, setDiff, setUnion, huS, hnu1, hnu2]
  -- Isolates of S[U2]
  let I : BSet n := fun u => U2 u && !nbrsB G U2 u
  have hI_sub_U2 : SubB I U2 := fun u hu => by simp [I] at hu; exact hu.1
  have hI_lt : 3 * sumW w I < F2 := by
    obtain ⟨u, v, hu, hv, huv⟩ := hU2_edge
    have h1 := hgap_bound (hU2S u hu) (hU2S v hv) huv (fun x hx => by
      change (U2 x && !nbrsB G U2 x) = true at hx
      rw [Bool.and_eq_true, Bool.not_eq_true'] at hx
      refine ⟨hU2S x hx.1, ?_, ?_⟩
      · intro hux
        have hn : nbrsB G U2 x = true := (mem_nbrsB_iff G U2 x).mpr ⟨u, hu, hux⟩
        rw [hx.2] at hn; cases hn
      · intro hvx
        have hn : nbrsB G U2 x = true := (mem_nbrsB_iff G U2 x).mpr ⟨v, hv, hvx⟩
        rw [hx.2] at hn; cases hn)
    have h2 := hg2 u v hu hv huv
    change sumW w I ≤ sumW w S - degIn G w S u - degIn G w S v at h1
    omega
  -- Edges inside Y have both endpoints in Dstar = D ∪ (I \ A)
  let Dstar : BSet n := setUnion D (setDiff I A)
  have hY_edge_no_nbr : ∀ {Ui : BSet n} {Fi : Nat},
      SubB Ui S → Fi ≤ F →
      (∀ u v, Ui u = true → Ui v = true → G u v → 3 * (s - degIn G w S u - degIn G w S v) < Fi) →
      ∀ e e' z, Y e = true → Y e' = true → G e e' → Ui e = true → Ui z = true → G e z → False := by
    intro Ui Fi hUiS hFiF hgi e e' z he he' hee' heU hzU hez
    have heS : S e = true := by simp [Y, setInter] at he; exact he.1
    have he'S : S e' = true := by simp [Y, setInter] at he'; exact he'.1
    have hzS : S z = true := hUiS z hzU
    have hg := hgi e z heU hzU hez
    have hdz : degIn G w S z ≤ a := hImax _ (degIn_indep_of_tf hStf hzS)
    have hde' := hdeg e' he'S
    have hde := degIn_add_le_of_edge_tf w hStf heS he'S hee'
    have hdisjA : sumW w (setDiff S (setUnion (nbrB G e) (nbrB G e'))) ≥ sumW w A := by
      refine sumW_le_of_sub w (fun x hx => ?_)
      simp only [setDiff, setUnion, nbrB, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at hx ⊢
      refine ⟨hA_sub_S x hx, ?_⟩
      have hne1 : ¬ G e x := fun h => by
        have hxX : X x = true := by simp only [X, setInter, Bool.and_eq_true]; exact ⟨hA_sub_S x hx, (mem_nbrsB_iff G A x).mpr ⟨x, hx, by exfalso; exact hXY_disj e ⟨by simp only [X, setInter, Bool.and_eq_true]; exact ⟨heS, (mem_nbrsB_iff G A e).mpr ⟨x, hx, hs.2 _ _ h⟩⟩, he⟩⟩⟩
        exact hXY_disj x ⟨hxX, hA_sub_Y x hx⟩
      have hne2 : ¬ G e' x := fun h => by
        have he'X : X e' = true := by simp only [X, setInter, Bool.and_eq_true]; exact ⟨he'S, (mem_nbrsB_iff G A e').mpr ⟨x, hx, hs.2 _ _ h⟩⟩
        exact hXY_disj e' ⟨he'X, he'⟩
      simp [adjB_false_iff, hne1, hne2]
    change degIn G w S e + degIn G w S e' + sumW w (setDiff S (setUnion (nbrB G e) (nbrB G e'))) = s at hde
    omega
  have hY_edge_Dstar : ∀ u v, Y u = true → Y v = true → G u v → Dstar u = true := fun u v hu hv huv => by
    have huS : S u = true := by simp [Y, setInter] at hu; exact hu.1
    have hnuA : A u = false := by
      cases hh : A u
      · rfl
      · have hvX : X v = true := by
          simp only [X, setInter, Bool.and_eq_true]
          exact ⟨by simp [Y, setInter] at hv; exact hv.1, (mem_nbrsB_iff G A v).mpr ⟨u, hh, huv⟩⟩
        exact False.elim (hXY_disj v ⟨hvX, hv⟩)
    by_cases h1 : U1 u = true
    · obtain ⟨z, hz, huz⟩ := hU1_deg u h1
      exact False.elim (hY_edge_no_nbr hU1S (by omega) hg1 u v z hu hv huv h1 hz huz)
    · by_cases h2 : U2 u = true
      · have hI_u : I u = true := by
          simp only [I, Bool.and_eq_true, Bool.not_eq_true', h2, true_and]
          cases hn : nbrsB G U2 u
          · rfl
          · obtain ⟨z, hz, hzu⟩ := (mem_nbrsB_iff G U2 u).mp hn
            exact False.elim (hY_edge_no_nbr hU2S (by omega) hg2 u v z hu hv huv h2 hz (hs.2 _ _ hzu))
        simp [Dstar, setUnion, setDiff, hI_u, hnuA]
      · have h1f : U1 u = false := by cases hh : U1 u <;> simp_all
        have h2f : U2 u = false := by cases hh : U2 u <;> simp_all
        simp [Dstar, D, setUnion, setDiff, huS, h1f, h2f]
  have hDstar_lt : 3 * sumW w Dstar < 2 * a - F := by
    have hAI_ind : IsIndep G (setUnion A I) := fun x y hx hy hxy => by
      simp only [setUnion, Bool.or_eq_true] at hx hy
      rcases hx with hxA | hxI <;> rcases hy with hyA | hyI
      · exact hAind x y hxA hyA hxy
      · simp only [I, Bool.and_eq_true, Bool.not_eq_true'] at hyI
        have hn : nbrsB G U2 y = true := (mem_nbrsB_iff G U2 y).mpr ⟨x, hA_sub_U2 x hxA, hxy⟩
        rw [hyI.2] at hn; cases hn
      · simp only [I, Bool.and_eq_true, Bool.not_eq_true'] at hxI
        have hn : nbrsB G U2 x = true := (mem_nbrsB_iff G U2 x).mpr ⟨y, hA_sub_U2 y hyA, hs.2 _ _ hxy⟩
        rw [hxI.2] at hn; cases hn
      · simp only [I, Bool.and_eq_true, Bool.not_eq_true'] at hxI hyI
        have hn : nbrsB G U2 x = true := (mem_nbrsB_iff G U2 x).mpr ⟨y, hyI.1, hs.2 _ _ hxy⟩
        rw [hxI.2] at hn; cases hn
    have hAI_le := hImax (setUnion A I) hAI_ind
    have hAI_eq : sumW w (setUnion A I) = sumW w A + sumW w (setDiff I A) := by
      have hd := sumW_union_disj w (A := A) (B := setDiff I A) (fun x ⟨h1, h2⟩ => by
        simp [setDiff, h1] at h2)
      have heq : sumW w (setUnion A (setDiff I A)) = sumW w (setUnion A I) :=
        sumW_congr w (fun x => by simp [setUnion, setDiff]; cases A x <;> cases I x <;> rfl)
      omega
    have hDs_le : sumW w Dstar ≤ sumW w D + sumW w (setDiff I A) := sumW_le_union_add w D (setDiff I A)
    have hIA_le : sumW w (setDiff I A) ≤ sumW w I :=
      sumW_le_of_sub w (fun x hx => by simp [setDiff] at hx; exact hx.1)
    omega
  -- Helper: a part P0 with complement J0 in S cannot contain any edge
  have hpart_indep : ∀ (P0 J0 : BSet n),
      (∀ u, P0 u = true → J0 u = false) →
      (∀ u, S u = true → P0 u = true ∨ J0 u = true) →
      SubB P0 S → SubB J0 S →
      (∀ u v, P0 u = true → P0 v = true → G u v → Dstar u = true ∧ Dstar v = true) →
      (∀ u v, J0 u = true → J0 v = true → G u v → Dstar u = true ∧ Dstar v = true) →
      IsIndep G P0 := by
    intro P0 J0 hPJ_disj hPJ_cov hP0S hJ0S hP_edge hJ_edge v1 v2 hv1 hv2 hv12
    have hD12 := hP_edge v1 v2 hv1 hv2 hv12
    have hv1S := hP0S v1 hv1; have hv2S := hP0S v2 hv2
    have hP_no_D : ∀ u v, P0 u = true → P0 v = true → Dstar u = false → ¬ G u v :=
      fun u v hu hv hnd huv => by have := (hP_edge u v hu hv huv).1; rw [hnd] at this; cases this
    have hJ_no_D : ∀ u v, J0 u = true → J0 v = true → Dstar u = false → ¬ G u v :=
      fun u v hu hv hnd huv => by have := (hJ_edge u v hu hv huv).1; rw [hnd] at this; cases this
    have hJminus_ind : IsIndep G (setDiff J0 Dstar) := fun u v hu hv huv => by
      simp only [setDiff, Bool.and_eq_true, Bool.not_eq_true'] at hu hv
      exact hJ_no_D u v hu.1 hv.1 hu.2 huv
    have hJminus_le := hImax (setDiff J0 Dstar) hJminus_ind
    have hd12 := degIn_add_le_of_edge_tf w hStf hv1S hv2S hv12
    have hsub_u : SubB (setUnion (setInter S (nbrB G v1)) (setInter S (nbrB G v2)))
        (setUnion Dstar (setDiff J0 Dstar)) := fun x hx => by
      simp only [setUnion, Bool.or_eq_true] at hx ⊢
      have hxS : S x = true := by rcases hx with h | h <;> (simp [setInter] at h; exact h.1)
      by_cases hD : Dstar x = true
      · exact Or.inl hD
      · have hDf : Dstar x = false := by cases hh : Dstar x <;> simp_all
        right; simp only [setDiff, Bool.and_eq_true, hDf, Bool.not_false, and_true]
        rcases hPJ_cov x hxS with hxP | hxJ
        · exfalso
          rcases hx with h | h
          · simp only [setInter, nbrB, Bool.and_eq_true, adjB_iff] at h
            exact hP_no_D x v1 hxP hv1 hDf (hs.2 _ _ h.2)
          · simp only [setInter, nbrB, Bool.and_eq_true, adjB_iff] at h
            exact hP_no_D x v2 hxP hv2 hDf (hs.2 _ _ h.2)
        · exact hxJ
    have hsum_d : degIn G w S v1 + degIn G w S v2 ≤ sumW w Dstar + a := by
      have hd := sumW_union_disj w (A := setInter S (nbrB G v1)) (B := setInter S (nbrB G v2))
        (fun x ⟨h1, h2⟩ => by
          simp only [setInter, nbrB, Bool.and_eq_true, adjB_iff] at h1 h2
          exact hStf v1 v2 x hv1S hv2S h1.1 hv12 h1.2 h2.2)
      have h1 := sumW_le_of_sub w hsub_u
      have h2 := sumW_le_union_add w Dstar (setDiff J0 Dstar)
      change sumW w (setUnion (setInter S (nbrB G v1)) (setInter S (nbrB G v2))) = degIn G w S v1 + degIn G w S v2 at hd
      omega
    have hdv1 := hdeg v1 hv1S; have hdv2 := hdeg v2 hv2S
    have hF_lt_a : F < a := by omega
    -- Both v1, v2 have neighbors in U1; at least one has a neighbor in U2 \ I
    have hex_U1 : ∀ v, S v = true → ∃ w1, U1 w1 = true ∧ G v w1 := fun v hv => by
      have hdv := hdeg v hv
      apply Classical.byContradiction; intro hno
      have hsub : SubB (setInter S (nbrB G v)) (setDiff S U1) := fun x hx => by
        simp only [setInter, nbrB, Bool.and_eq_true, adjB_iff] at hx
        have hnx : U1 x = false := by cases hh : U1 x; rfl; exact False.elim (hno ⟨x, hh, hx.2⟩)
        simp [setDiff, hx.1, hnx]
      have hle := sumW_le_of_sub w hsub; change degIn G w S v ≤ _ at hle; omega
    have hex_U2I : ∃ v w2, (v = v1 ∨ v = v2) ∧ setDiff U2 I w2 = true ∧ G v w2 := by
      apply Classical.byContradiction; intro hno
      have hsub : SubB (setUnion (setInter S (nbrB G v1)) (setInter S (nbrB G v2)))
          (setUnion (setDiff S U2) I) := fun x hx => by
        simp only [setUnion, Bool.or_eq_true] at hx ⊢
        have hxS : S x = true := by rcases hx with h | h <;> (simp [setInter] at h; exact h.1)
        by_cases hxU2 : U2 x = true
        · right; apply Classical.byContradiction; intro hnotI
          have hIf : I x = false := by cases hh : I x <;> simp_all
          have hmem : setDiff U2 I x = true := by simp [setDiff, hxU2, hIf]
          rcases hx with h | h
          · simp only [setInter, nbrB, Bool.and_eq_true, adjB_iff] at h
            exact hno ⟨v1, x, Or.inl rfl, hmem, h.2⟩
          · simp only [setInter, nbrB, Bool.and_eq_true, adjB_iff] at h
            exact hno ⟨v2, x, Or.inr rfl, hmem, h.2⟩
        · left; have hU2f : U2 x = false := by cases hh : U2 x <;> simp_all
          simp [setDiff, hxS, hU2f]
      have hd := sumW_union_disj w (A := setInter S (nbrB G v1)) (B := setInter S (nbrB G v2))
        (fun x ⟨h1, h2⟩ => by
          simp only [setInter, nbrB, Bool.and_eq_true, adjB_iff] at h1 h2
          exact hStf v1 v2 x hv1S hv2S h1.1 hv12 h1.2 h2.2)
      have h1 := sumW_le_of_sub w hsub
      have h2 := sumW_le_union_add w (setDiff S U2) I
      change sumW w (setUnion (setInter S (nbrB G v1)) (setInter S (nbrB G v2))) = degIn G w S v1 + degIn G w S v2 at hd
      omega
    -- After renaming (v1', v2'), pick w1 ∈ U1 seeing v1', w2 ∈ U2 \ I seeing v2'
    have hstep_gap : ∀ (v : Fin n) (Ui : BSet n) (Fi : Nat) (wi bi : Fin n),
        P0 v = true → Ui wi = true → Ui bi = true →
        J0 wi = true → P0 bi = true → Dstar wi = false → Dstar bi = false →
        G v wi → G wi bi →
        (∀ u v', Ui u = true → Ui v' = true → G u v' → 3 * (s - degIn G w S u - degIn G w S v') < Fi) →
        SubB Ui S →
        3 * degIn G w P0 v + 3 * (sumW w J0 - a) < Fi := fun v Ui Fi wi bi hvP hwU hbU hwJ hbP hwD hbD hvw hwb hgi hUiS => by
      have hcov : ∀ x, setUnion (setInter P0 (nbrB G v)) (setDiff J0 (nbrB G bi)) x = true →
          S x = true ∧ ¬ G wi x ∧ ¬ G bi x := fun x hx => by
        simp only [setUnion, Bool.or_eq_true] at hx
        rcases hx with hx1 | hx2
        · simp only [setInter, nbrB, Bool.and_eq_true, adjB_iff] at hx1
          exact ⟨hP0S x hx1.1,
            fun h => hStf v wi x (hP0S v hvP) (hJ0S wi hwJ) (hP0S x hx1.1) hvw hx1.2 h,
            hP_no_D bi x hbP hx1.1 hbD⟩
        · simp only [setDiff, nbrB, Bool.and_eq_true, Bool.not_eq_true', adjB_false_iff] at hx2
          exact ⟨hJ0S x hx2.1, hJ_no_D wi x hwJ hx2.1 hwD, hx2.2⟩
      have hd := sumW_union_disj w (A := setInter P0 (nbrB G v)) (B := setDiff J0 (nbrB G bi))
        (fun x ⟨h1, h2⟩ => by
          simp only [setInter, setDiff, Bool.and_eq_true] at h1 h2
          have := hPJ_disj x h1.1; rw [h2.1] at this; cases this)
      have hgap := hgap_bound (hUiS wi hwU) (hUiS bi hbU) hwb hcov
      have hJ_miss : sumW w J0 ≤ a + sumW w (setDiff J0 (nbrB G bi)) := by
        have hp := degIn_add_miss G w J0 bi
        have hbi_le : degIn G w J0 bi ≤ a :=
          hImax _ (fun x y hx hy hxy => by
            simp only [setInter, nbrB, Bool.and_eq_true, adjB_iff] at hx hy
            exact hStf bi x y (hP0S bi hbP) (hJ0S x hx.1) (hJ0S y hy.1) hx.2 hy.2 hxy)
        omega
      have hg := hgi wi bi hwU hbU hwb
      change sumW w (setUnion (setInter P0 (nbrB G v)) (setDiff J0 (nbrB G bi))) =
        degIn G w P0 v + sumW w (setDiff J0 (nbrB G bi)) at hd
      omega
    have hnot_D_U1 : ∀ x, U1 x = true → Dstar x = false := fun x hx => by
      cases hh : Dstar x
      · rfl
      · exfalso
        simp only [Dstar, setUnion, Bool.or_eq_true] at hh
        rcases hh with hD | hIA
        · simp [D, setDiff, setUnion, hx] at hD
        · simp only [setDiff, Bool.and_eq_true, Bool.not_eq_true'] at hIA
          have hxU2 : U2 x = true := hI_sub_U2 x hIA.1
          have hxA : A x = true := by simp [A, setInter, hx, hxU2]
          rw [hxA] at hIA; cases hIA.2
    have hnot_D_U2I : ∀ x, U2 x = true → I x = false → Dstar x = false := fun x hx hI => by
      simp [Dstar, D, setUnion, setDiff, hx, hI]
    have hdeg_split : ∀ v, degIn G w S v = degIn G w P0 v + degIn G w J0 v := fun v => by
      have hd := sumW_union_disj w (A := setInter P0 (nbrB G v)) (B := setInter J0 (nbrB G v))
        (fun x ⟨h1, h2⟩ => by
          simp only [setInter, Bool.and_eq_true] at h1 h2
          have := hPJ_disj x h1.1; rw [h2.1] at this; cases this)
      have heq : sumW w (setUnion (setInter P0 (nbrB G v)) (setInter J0 (nbrB G v))) =
          degIn G w S v := sumW_congr w (fun x => by
        simp only [setUnion, setInter]
        cases hSx : S x
        · have hPf : P0 x = false := by cases hh : P0 x; rfl; rw [hP0S x hh] at hSx; cases hSx
          have hJf : J0 x = false := by cases hh : J0 x; rfl; rw [hJ0S x hh] at hSx; cases hSx
          simp [hPf, hJf]
        · rcases hPJ_cov x hSx with hP | hJ
          · simp [hP, hPJ_disj x hP]
          · have hPf : P0 x = false := by cases hh : P0 x; rfl; have := hPJ_disj x hh; rw [hJ] at this; cases this
            simp [hJ, hPf])
      change sumW w _ = _ + _ at hd; unfold degIn at *; omega
    have hdegJ_disj : degIn G w J0 v1 + degIn G w J0 v2 ≤ sumW w J0 := by
      have hd := sumW_union_disj w (A := setInter J0 (nbrB G v1)) (B := setInter J0 (nbrB G v2))
        (fun x ⟨h1, h2⟩ => by
          simp only [setInter, nbrB, Bool.and_eq_true, adjB_iff] at h1 h2
          exact hStf v1 v2 x hv1S hv2S (hJ0S x h1.1) hv12 h1.2 h2.2)
      have hle := sumW_le_of_sub w (A := setUnion (setInter J0 (nbrB G v1)) (setInter J0 (nbrB G v2))) (B := J0)
        (fun x hx => by simp [setUnion, setInter] at hx; rcases hx with h | h <;> exact h.1)
      unfold degIn; omega
    have hclose : ∀ va vb, P0 va = true → P0 vb = true →
        (∃ w1, U1 w1 = true ∧ G va w1) →
        (∃ w2, setDiff U2 I w2 = true ∧ G vb w2) →
        degIn G w J0 va + degIn G w J0 vb ≤ sumW w J0 → False := by
      intro va vb hva hvb ⟨w1, hw1U, hvaw1⟩ ⟨w2, hw2UI, hvbw2⟩ hdJ_bd
      simp only [setDiff, Bool.and_eq_true, Bool.not_eq_true'] at hw2UI
      obtain ⟨b1, hb1U, hw1b1⟩ := hU1_deg w1 hw1U
      have hnbr2 : nbrsB G U2 w2 = true := by
        cases hh : nbrsB G U2 w2
        · exfalso; have : I w2 = true := by simp [I, hw2UI.1, hh]
          rw [this] at hw2UI; cases hw2UI.2
        · rfl
      obtain ⟨b2, hb2U, hb2w2⟩ := (mem_nbrsB_iff G U2 w2).mp hnbr2
      have hw2b2 : G w2 b2 := hs.2 _ _ hb2w2
      have hw1D := hnot_D_U1 w1 hw1U
      have hb1D := hnot_D_U1 b1 hb1U
      have hw2D := hnot_D_U2I w2 hw2UI.1 hw2UI.2
      have hb2I : I b2 = false := by
        cases hh : I b2
        · rfl
        · simp only [I, Bool.and_eq_true, Bool.not_eq_true'] at hh
          have hn : nbrsB G U2 b2 = true := (mem_nbrsB_iff G U2 b2).mpr ⟨w2, hw2UI.1, hs.2 _ _ hb2w2⟩
          rw [hh.2] at hn; cases hn
      have hb2D := hnot_D_U2I b2 hb2U hb2I
      have hw1J : J0 w1 = true := by
        rcases hPJ_cov w1 (hU1S w1 hw1U) with hP | hJ
        · exact False.elim (hP_no_D w1 va hP hva hw1D (hs.2 _ _ hvaw1))
        · exact hJ
      have hb1P : P0 b1 = true := by
        rcases hPJ_cov b1 (hU1S b1 hb1U) with hP | hJ
        · exact hP
        · exact False.elim (hJ_no_D w1 b1 hw1J hJ hw1D hw1b1)
      have hw2J : J0 w2 = true := by
        rcases hPJ_cov w2 (hU2S w2 hw2UI.1) with hP | hJ
        · exact False.elim (hP_no_D w2 vb hP hvb hw2D (hs.2 _ _ hvbw2))
        · exact hJ
      have hb2P : P0 b2 = true := by
        rcases hPJ_cov b2 (hU2S b2 hb2U) with hP | hJ
        · exact hP
        · exact False.elim (hJ_no_D w2 b2 hw2J hJ hw2D hw2b2)
      have hg1_bd := hstep_gap va U1 F1 w1 b1 hva hw1U hb1U hw1J hb1P hw1D hb1D hvaw1 hw1b1 hg1 hU1S
      have hg2_bd := hstep_gap vb U2 F2 w2 b2 hvb hw2UI.1 hb2U hw2J hb2P hw2D hb2D hvbw2 hw2b2 hg2 hU2S
      have hdva := hdeg va (hP0S va hva); have hdvb := hdeg vb (hP0S vb hvb)
      have hsp1 := hdeg_split va; have hsp2 := hdeg_split vb
      omega
    obtain ⟨v0, w2, hvv, hw2UI, hvw2⟩ := hex_U2I
    rcases hvv with rfl | rfl
    · exact hclose v2 v0 hv2 hv1 (hex_U1 v2 hv2S) ⟨w2, hw2UI, hvw2⟩ (by omega)
    · exact hclose v1 v0 hv1 hv2 (hex_U1 v1 hv1S) ⟨w2, hw2UI, hvw2⟩ hdegJ_disj
  have hX_ind : IsIndep G X := hpart_indep X Y
    (fun u hu => by cases hh : Y u; rfl; exact False.elim (hXY_disj u ⟨hu, hh⟩))
    hXY_cov
    (fun u hu => by simp [X, setInter] at hu; exact hu.1)
    (fun u hu => by simp [Y, setInter] at hu; exact hu.1)
    (fun u v hu hv huv => ⟨hX_edge_D u v hu hv huv |> fun h => by simp [Dstar, setUnion, h],
      hX_edge_D v u hv hu (hs.2 _ _ huv) |> fun h => by simp [Dstar, setUnion, h]⟩)
    (fun u v hu hv huv => ⟨hY_edge_Dstar u v hu hv huv, hY_edge_Dstar v u hv hu (hs.2 _ _ huv)⟩)
  have hY_ind : IsIndep G Y := hpart_indep Y X
    (fun u hu => by cases hh : X u; rfl; exact False.elim (hXY_disj u ⟨hh, hu⟩))
    (fun u hu => (hXY_cov u hu).symm)
    (fun u hu => by simp [Y, setInter] at hu; exact hu.1)
    (fun u hu => by simp [X, setInter] at hu; exact hu.1)
    (fun u v hu hv huv => ⟨hY_edge_Dstar u v hu hv huv, hY_edge_Dstar v u hv hu (hs.2 _ _ huv)⟩)
    (fun u v hu hv huv => ⟨hX_edge_D u v hu hv huv |> fun h => by simp [Dstar, setUnion, h],
      hX_edge_D v u hv hu (hs.2 _ _ huv) |> fun h => by simp [Dstar, setUnion, h]⟩)
  have hX_le := hImax X hX_ind
  have hY_le := hImax Y hY_ind
  omega

/-! Corollary (13) of `two_subsets_lemma` in exact `Nat` form. -/
private theorem two_subsets_cor {n : Nat} {G : Rel n} {w : Fin n → Nat} {a : Nat}
    (hs : Simple G) (_hwp : ∀ x, 0 < w x)
    (hImax : ∀ I : BSet n, IsIndep G I → sumW w I ≤ a)
    {S : BSet n} (hStf : TriangleFreeOn G (fun u => S u = true))
    (hs_gt : 2 * a < sumW w S)
    (hdeg : ∀ u, S u = true → 2 * a < 3 * degIn G w S u)
    {U W : BSet n} (hUS : SubB U S) (hWS : SubB W S)
    (hlU : 3 * sumW w (setDiff S U) < 2 * a)
    (hlW : sumW w (setDiff S W) < a)
    (hAind : IsIndep G (setInter U W))
    {FU FW : Nat}
    (hgU : ∀ u v, U u = true → U v = true → G u v →
      3 * (sumW w S - degIn G w S u - degIn G w S v) < FU)
    (hgW : ∀ u v, W u = true → W v = true → G u v →
      3 * (sumW w S - degIn G w S u - degIn G w S v) < FW) :
    3 * sumW w S ≤ 3 * sumW w (setDiff S U) + FU + 3 * sumW w (setDiff S W) + FW + a := by
  have h8 := two_subsets_lemma hs _hwp hImax hStf hs_gt hdeg hUS hWS hlU hlW hAind hgU hgW
  have hinc := sumW_union_add_inter w U W
  have hpU := sumW_inter_add_diff w S U
  have hpW := sumW_inter_add_diff w S W
  have hpUW := sumW_inter_add_diff w S (setUnion U W)
  have hUe : sumW w (setInter S U) = sumW w U :=
    sumW_congr w (fun x => by
      simp only [setInter]
      cases hx : U x
      · simp
      · rw [hUS x hx]; rfl)
  have hWe : sumW w (setInter S W) = sumW w W :=
    sumW_congr w (fun x => by
      simp only [setInter]
      cases hx : W x
      · simp
      · rw [hWS x hx]; rfl)
  have hUWe : sumW w (setInter S (setUnion U W)) = sumW w (setUnion U W) :=
    sumW_congr w (fun x => by
      simp only [setInter, setUnion]
      cases h1 : U x <;> cases h2 : W x
      · simp
      · simp [hWS x h2]
      · simp [hUS x h1]
      · simp [hUS x h1])
  omega

/-! Main contradiction: no maximal `K_5`-free graph satisfies `Hyp G w M`. -/
private theorem no_max_hyp {n : Nat} {G : Rel n} {w : Fin n → Nat} {M : Nat}
    (h : Hyp G w M)
    (hmaxG : ∀ u v, u ≠ v → ¬ G u v →
      ∃ a b c, G a b ∧ G a c ∧ G b c ∧
        G u a ∧ G u b ∧ G u c ∧ G v a ∧ G v b ∧ G v c) : False := by
  have hs := h.1
  have hk5 := h.2.1
  have hM := h.2.2.1
  have htot := h.2.2.2.1
  have hwp := h.2.2.2.2.1
  have htf_bd : ∀ S : BSet n, TriangleFreeOn G (fun x => S x = true) → sumW w S < 6 * M :=
    fun _ hS => tf_lt_of_hyp h hS
  have hk4_bd : ∀ S : BSet n, K4FreeOn G (fun x => S x = true) → sumW w S < 9 * M :=
    fun _ hS => k4_lt_of_hyp h hS
  -- Section 3: fix max-weight independent set Q
  obtain ⟨Q, _, hQind, hQmax_p, hQdom⟩ := exists_max_indep_w G hs w
  have hQmax : ∀ I : BSet n, IsIndep G I → sumW w I ≤ sumW w Q :=
    fun I hI => hQmax_p I (fun x _ => hwp x) hI
  let a := sumW w Q
  let O : BSet n := setCompl Q
  have ha_lt : a < 3 * M := indep_lt h hQind
  have ha_gt : 2 * M < a := max_indep_gt h hk4_bd hQind hQmax_p
  have hOQ_sum : sumW w O + a = 12 * M := by
    have hcomp := sumW_add_compl w Q
    change a + sumW w O = totalW w at hcomp; omega
  have hQne : NonemptyB Q := exists_mem_pos_of_sumW_pos w (by omega) |> fun ⟨q, hq, _⟩ => ⟨q, hq⟩
  let Z : Fin n → BSet n := fun x => setInter Q (nbrB G x)
  let t : Fin n → Nat := fun x => sumW w (Z x)
  have ht_pos : ∀ x, O x = true → 0 < t x := fun x hx => by
    have hxQ : Q x = false := by simp [O, setCompl] at hx; exact hx
    obtain ⟨q, hq, hxq⟩ := hQdom x (hwp x) hxQ
    exact sumW_pos_of_mem w (by simp [Z, setInter, nbrB, hq, (adjB_iff G x q).mpr hxq]) (hwp q)
  have ht_le : ∀ x, t x ≤ a := fun x =>
    sumW_le_of_sub w (fun q hq => by simp [Z, setInter] at hq; exact hq.1)
  have hcomplete_iff : ∀ x, t x = a ↔ ∀ q, Q q = true → G q x := fun x => by
    constructor
    · intro heq q hq
      have hsub := sumW_inter_add_diff w Q (nbrB G x)
      have h0 : sumW w (setDiff Q (nbrB G x)) = 0 := by change t x + _ = a at hsub; omega
      have hzero := (sumW_eq_zero_iff w _).mp h0
      apply Classical.byContradiction; intro hnot
      have hm : setDiff Q (nbrB G x) q = true := by
        simp [setDiff, nbrB, adjB_false_iff, hq]
        exact fun h => hnot (hs.2 _ _ h)
      have := hzero q hm; have := hwp q; omega
    · intro hall
      exact sumW_congr w (fun q => by
        simp only [Z, setInter, nbrB]
        cases hq : Q q
        · simp
        · simp [(adjB_iff G x q).mpr (hs.2 _ _ (hall q hq))])
  -- Every partial exterior vertex has a blue neighbor in O
  have hred_free := red_k4_free h hQind hQmax_p
  have hblue_at_partial : ∀ x, O x = true → t x < a →
      ∃ y, O y = true ∧ G x y ∧ ¬ IsRed G Q x y := fun x hx htlt => by
    have hnotc : ¬ ∀ q, Q q = true → G q x := fun hall => by
      have := (hcomplete_iff x).mpr hall; omega
    obtain ⟨q, hq, hnqx⟩ : ∃ q, Q q = true ∧ ¬ G q x := by
      apply Classical.byContradiction; intro hno
      exact hnotc (fun q hq => Classical.byContradiction (fun hn => hno ⟨q, hq, hn⟩))
    have hxQ : Q x = false := by simp [O, setCompl] at hx; exact hx
    have hne : q ≠ x := fun heq => by rw [heq, hxQ] at hq; cases hq
    obtain ⟨u1, u2, u3, h12, h13, h23, hq1, hq2, hq3, hx1, hx2, hx3⟩ := hmaxG q x hne hnqx
    have hO1 : Q u1 = false := by cases hh : Q u1; rfl; exact False.elim (hQind q u1 hq hh hq1)
    have hO2 : Q u2 = false := by cases hh : Q u2; rfl; exact False.elim (hQind q u2 hq hh hq2)
    have hO3 : Q u3 = false := by cases hh : Q u3; rfl; exact False.elim (hQind q u3 hq hh hq3)
    apply Classical.byContradiction; intro hno
    have hr1 : IsRed G Q x u1 := Classical.byContradiction (fun hn => hno ⟨u1, by simp [O, setCompl, hO1], hx1, hn⟩)
    have hr2 : IsRed G Q x u2 := Classical.byContradiction (fun hn => hno ⟨u2, by simp [O, setCompl, hO2], hx2, hn⟩)
    have hr3 : IsRed G Q x u3 := Classical.byContradiction (fun hn => hno ⟨u3, by simp [O, setCompl, hO3], hx3, hn⟩)
    let vf : Fin 4 → Fin n := fun i => match i.val with | 0 => x | 1 => u1 | 2 => u2 | _ => u3
    have hsym_red : ∀ u v, IsRed G Q u v → IsRed G Q v u := fun u v ⟨huv, w0, hw0, h1, h2⟩ =>
      ⟨hs.2 _ _ huv, w0, hw0, h2, h1⟩
    refine hred_free ⟨vf, fun i => by
      rcases fin4_covR i with rfl | rfl | rfl | rfl
      · exact hxQ
      · exact hO1
      · exact hO2
      · exact hO3, fun i j hij => ?_⟩
    rcases fin4_covR i with rfl | rfl | rfl | rfl <;> rcases fin4_covR j with rfl | rfl | rfl | rfl
    · exact absurd rfl hij
    · exact hr1
    · exact hr2
    · exact hr3
    · exact hsym_red _ _ hr1
    · exact absurd rfl hij
    · exact ⟨h12, q, hq, hq1, hq2⟩
    · exact ⟨h13, q, hq, hq1, hq3⟩
    · exact hsym_red _ _ hr2
    · exact ⟨hs.2 _ _ h12, q, hq, hq2, hq1⟩
    · exact absurd rfl hij
    · exact ⟨h23, q, hq, hq2, hq3⟩
    · exact hsym_red _ _ hr3
    · exact ⟨hs.2 _ _ h13, q, hq, hq3, hq1⟩
    · exact ⟨hs.2 _ _ h23, q, hq, hq3, hq2⟩
    · exact absurd rfl hij
  -- Partial vertices exist (from exterior K_4)
  have hex_part : ∃ x, O x = true ∧ t x < a := by
    obtain ⟨v, hvQ, hk4⟩ := exists_exterior_k4 h hk4_bd hQind
    obtain ⟨q0, hq0⟩ := hQne
    have hnot_all : ¬ (G q0 (v 0) ∧ G q0 (v 1) ∧ G q0 (v 2) ∧ G q0 (v 3)) :=
      fun ⟨h0, h1, h2, h3⟩ => hk5 (v 0) (v 1) (v 2) (v 3) q0
        (hk4 0 1 (by decide)) (hk4 0 2 (by decide)) (hk4 0 3 (by decide)) (hs.2 _ _ h0)
        (hk4 1 2 (by decide)) (hk4 1 3 (by decide)) (hs.2 _ _ h1)
        (hk4 2 3 (by decide)) (hs.2 _ _ h2) (hs.2 _ _ h3)
    have hex_i : ∃ i : Fin 4, ¬ G q0 (v i) := by
      apply Classical.byContradiction; intro hno
      exact hnot_all ⟨Classical.byContradiction (fun hn => hno ⟨0, hn⟩),
        Classical.byContradiction (fun hn => hno ⟨1, hn⟩),
        Classical.byContradiction (fun hn => hno ⟨2, hn⟩),
        Classical.byContradiction (fun hn => hno ⟨3, hn⟩)⟩
    obtain ⟨i, hni⟩ := hex_i
    refine ⟨v i, by simp [O, setCompl, hvQ i], ?_⟩
    have hle := ht_le (v i)
    have hne : t (v i) ≠ a := fun heq => hni ((hcomplete_iff (v i)).mp heq q0 hq0)
    omega
  -- Minimum exterior neighborhood z
  have hOne : NonemptyB O := let ⟨x, hx, _⟩ := hex_part; ⟨x, hx⟩
  obtain ⟨x0, hx0O, hx0_min⟩ := exists_min_on_bset O hOne t
  let z := t x0
  have hz_pos : 0 < z := ht_pos x0 hx0O
  have ht_blue_disj : ∀ x y, G x y → ¬ IsRed G Q x y → t x + t y ≤ a := fun x y hxy hnr => by
    have hd := sumW_union_disj w (A := Z x) (B := Z y) (fun q ⟨h1, h2⟩ => by
      simp only [Z, setInter, nbrB, Bool.and_eq_true, adjB_iff] at h1 h2
      exact hnr ⟨hxy, q, h1.1, hs.2 _ _ h1.2, hs.2 _ _ h2.2⟩)
    have hle := sumW_le_of_sub w (A := setUnion (Z x) (Z y)) (B := Q)
      (fun q hq => by simp [setUnion, Z, setInter] at hq; rcases hq with h | h <;> exact h.1)
    change sumW w (setUnion (Z x) (Z y)) = t x + t y at hd; omega
  have ht_partial_bd : ∀ x, O x = true → t x < a → t x + z ≤ a := fun x hx htlt => by
    obtain ⟨y, hyO, hxy, hnr⟩ := hblue_at_partial x hx htlt
    have := ht_blue_disj x y hxy hnr
    have := hx0_min y hyO
    omega
  have hz_le_half : 2 * z ≤ a := by
    obtain ⟨x, hx, htlt⟩ := hex_part
    have := ht_partial_bd x hx htlt
    have := hx0_min x hx
    omega
  -- Red-edge converse: for edge uv in O, IsRed G Q u v ↔ a < t u + t v
  have hred_iff : ∀ u v, O u = true → O v = true → G u v → (IsRed G Q u v ↔ a < t u + t v) := by
    intro u v hu hv huv
    constructor
    · rintro ⟨_, q, hq, hqu, hqv⟩
      let Cuv := commonB G u v
      have hCO_lt : sumW w (setInter Cuv O) < 4 * M := by
        have hp := sumW_inter_add_diff w (setInter Cuv O) (nbrB G q)
        have h1 : sumW w (setInter (setInter Cuv O) (nbrB G q)) ≤ a :=
          hQmax _ (fun y1 y2 h1 h2 hy12 => by
            simp only [setInter, Cuv, commonB, nbrB, Bool.and_eq_true, adjB_iff] at h1 h2
            exact hk5 q u v y1 y2 hqu hqv h1.2 h2.2 huv h1.1.1.1 h2.1.1.1 h1.1.1.2 h2.1.1.2 hy12)
        have h2 : sumW w (setDiff (setInter Cuv O) (nbrB G q)) ≤ sumW w (setDiff O (nbrB G q)) :=
          sumW_le_of_sub w (fun y hy => by simp [setDiff, setInter] at hy ⊢; exact ⟨hy.1.2, hy.2⟩)
        have hq_miss := miss_lt h q
        have hq_part := sumW_inter_add_diff w (setCompl (nbrB G q)) Q
        have hQ_sub : sumW w (setInter (setCompl (nbrB G q)) Q) = a :=
          sumW_congr w (fun y => by
            simp only [setInter, setCompl, nbrB]
            cases hy : Q y
            · simp
            · simp [(adjB_false_iff G q y).mpr (hQind q y hq hy)])
        have hO_diff : sumW w (setDiff (setCompl (nbrB G q)) Q) = sumW w (setDiff O (nbrB G q)) :=
          sumW_congr w (fun y => by simp [setDiff, setCompl, O]; cases Q y <;> cases nbrB G q y <;> rfl)
        omega
      have hmiss_O : ∀ x, sumW w (setDiff O (nbrB G x)) + a < 4 * M + t x := fun x => by
        have hx_miss := miss_lt h x
        have hx_part := sumW_inter_add_diff w (setCompl (nbrB G x)) Q
        have h1 : sumW w (setInter (setCompl (nbrB G x)) Q) + t x = a := by
          have hp := sumW_inter_add_diff w Q (nbrB G x)
          have heq : sumW w (setInter (setCompl (nbrB G x)) Q) = sumW w (setDiff Q (nbrB G x)) :=
            sumW_congr w (fun y => by simp [setInter, setDiff, setCompl]; cases Q y <;> cases nbrB G x y <;> rfl)
          change t x + _ = a at hp; omega
        have h2 : sumW w (setDiff (setCompl (nbrB G x)) Q) = sumW w (setDiff O (nbrB G x)) :=
          sumW_congr w (fun y => by simp [setDiff, setCompl, O]; cases Q y <;> cases nbrB G x y <;> rfl)
        omega
      have hcov : ∀ y, O y = true → setInter Cuv O y = true ∨ setDiff O (nbrB G u) y = true ∨ setDiff O (nbrB G v) y = true := by
        intro y hy
        by_cases h1 : G u y
        · by_cases h2 : G v y
          · exact Or.inl (by simp [Cuv, commonB, setInter, nbrB, adjB_iff, hy, h1, h2])
          · exact Or.inr (Or.inr (by simp [setDiff, nbrB, adjB_false_iff, hy, h2]))
        · exact Or.inr (Or.inl (by simp [setDiff, nbrB, adjB_false_iff, hy, h1]))
      have hsub : SubB O (setUnion (setInter Cuv O) (setUnion (setDiff O (nbrB G u)) (setDiff O (nbrB G v)))) := by
        intro y hy; simp only [setUnion, Bool.or_eq_true]; exact hcov y hy
      have hle := sumW_le_of_sub w hsub
      have hu1 := sumW_le_union_add w (setInter Cuv O) (setUnion (setDiff O (nbrB G u)) (setDiff O (nbrB G v)))
      have hu2 := sumW_le_union_add w (setDiff O (nbrB G u)) (setDiff O (nbrB G v))
      have hmu := hmiss_O u; have hmv := hmiss_O v
      omega
    · intro hgt
      have hdisj : ¬ (∀ q, ¬ (Z u q = true ∧ Z v q = true)) := fun hd => by
        have h1 := sumW_union_disj w hd
        have h2 := sumW_le_of_sub w (A := setUnion (Z u) (Z v)) (B := Q)
          (fun q hq => by simp [setUnion, Z, setInter] at hq; rcases hq with h | h <;> exact h.1)
        change sumW w (setUnion (Z u) (Z v)) = t u + t v at h1; omega
      obtain ⟨q, h1, h2⟩ : ∃ q, Z u q = true ∧ Z v q = true := by
        apply Classical.byContradiction; intro hno
        exact hdisj (fun q h => hno ⟨q, h⟩)
      simp only [Z, setInter, nbrB, Bool.and_eq_true, adjB_iff] at h1 h2
      exact ⟨huv, q, h1.1, hs.2 _ _ h1.2, hs.2 _ _ h2.2⟩
  -- Equation (6): red and blue neighborhoods F_x, M_x
  let Mset : Fin n → BSet n := fun x u => O u && adjB G x u && decide (t x + t u ≤ a)
  let Fset : Fin n → BSet n := fun x u => O u && adjB G x u && decide (a < t x + t u)
  have hM_lt : ∀ x, O x = true → 3 * sumW w (Mset x) + 3 * a + t x < 12 * M := fun x hx => by
    have hE : Eligible G w (setUnion Q (Mset x)) (Z x) :=
      ⟨fun v _ => hwp v, fun v _ => hwp v,
       let ⟨q, hq⟩ := hQne; ⟨q, by simp [setUnion, hq]⟩,
       exists_mem_pos_of_sumW_pos w (ht_pos x hx) |> fun ⟨q, hq, _⟩ => ⟨q, hq⟩,
       fun u q hu hq huq => by
         simp only [Z, setInter, nbrB, Bool.and_eq_true, adjB_iff] at hq
         simp only [setUnion, Bool.or_eq_true] at hu
         rcases hu with huQ | huM
         · exact hQind u q huQ hq.1 huq
         · simp only [Mset, Bool.and_eq_true, adjB_iff, decide_eq_true_eq] at huM
           have hnr : ¬ IsRed G Q x u := fun hr => by
             have := (hred_iff x u hx huM.1.1 huM.1.2).mp hr; omega
           exact hnr ⟨huM.1.2, q, hq.1, hs.2 _ _ hq.2, hs.2 _ _ huq⟩⟩
    have hlt := h.2.2.2.2.2 _ _ hE
    have hd := sumW_union_disj w (A := Q) (B := Mset x) (fun u ⟨h1, h2⟩ => by
      simp only [Mset, O, setCompl, Bool.and_eq_true, Bool.not_eq_true'] at h2
      rw [h2.1.1] at h1; cases h1)
    change sumW w (setUnion Q (Mset x)) = a + sumW w (Mset x) at hd
    change 3 * sumW w (setUnion Q (Mset x)) + t x < 12 * M at hlt
    omega
  have hF_gt : ∀ x, O x = true → 12 * M + 3 * a < 3 * sumW w (Fset x) + 2 * t x := fun x hx => by
    have hFM_sum : sumW w (Fset x) + sumW w (Mset x) = sumW w (setInter O (nbrB G x)) := by
      have hd := sumW_union_disj w (A := Fset x) (B := Mset x) (fun u ⟨h1, h2⟩ => by
        simp only [Fset, Mset, Bool.and_eq_true, decide_eq_true_eq] at h1 h2; omega)
      have heq : sumW w (setUnion (Fset x) (Mset x)) = sumW w (setInter O (nbrB G x)) :=
        sumW_congr w (fun u => by
          simp only [setUnion, Fset, Mset, setInter, nbrB]
          cases O u <;> cases adjB G x u <;> simp; omega)
      omega
    have hsplit : sumW w (setInter O (nbrB G x)) + t x = wdeg G w x := by
      have hd := sumW_union_disj w (A := setInter O (nbrB G x)) (B := Z x) (fun u ⟨h1, h2⟩ => by
        simp only [setInter, Z, O, setCompl, Bool.and_eq_true, Bool.not_eq_true'] at h1 h2
        rw [h1.1] at h2; cases h2.1)
      have heq : sumW w (setUnion (setInter O (nbrB G x)) (Z x)) = wdeg G w x :=
        sumW_congr w (fun u => by
          simp only [setUnion, setInter, Z, O, setCompl, nbrB]
          cases Q u <;> cases adjB G x u <;> simp)
      change sumW w (setUnion (setInter O (nbrB G x)) (Z x)) = sumW w (setInter O (nbrB G x)) + t x at hd
      omega
    have hdw := wdeg_gt h x
    have hml := hM_lt x hx
    omega
  -- F_{x0} is complete to Q, triangle-free, and contains an edge
  have hF0_comp : ∀ u, Fset x0 u = true → ∀ q, Q q = true → G q u := fun u hu => by
    simp only [Fset, Bool.and_eq_true, adjB_iff, decide_eq_true_eq] at hu
    refine (hcomplete_iff u).mp ?_
    have hle := ht_le u
    by_cases hlt : t u < a
    · have := ht_partial_bd u hu.1.1 hlt; omega
    · omega
  have hF0_tf : TriangleFreeOn G (fun u => Fset x0 u = true) := by
    intro u1 u2 u3 h1 h2 h3 h12 h13 h23
    obtain ⟨q0, hq0, _⟩ := exists_mem_pos_of_sumW_pos w hz_pos
    simp only [Z, setInter, nbrB, Bool.and_eq_true, adjB_iff] at hq0
    have ha1 := hF0_comp u1 h1 q0 hq0.1
    have ha2 := hF0_comp u2 h2 q0 hq0.1
    have ha3 := hF0_comp u3 h3 q0 hq0.1
    simp only [Fset, Bool.and_eq_true, adjB_iff] at h1 h2 h3
    exact hk5 q0 x0 u1 u2 u3 (hs.2 _ _ hq0.2) ha1 ha2 ha3 h1.1.2 h2.1.2 h3.1.2 h12 h13 h23
  have hF0_edge : ∃ u1 u2, Fset x0 u1 = true ∧ Fset x0 u2 = true ∧ G u1 u2 := by
    have hf0 := hF_gt x0 hx0O
    apply Classical.byContradiction; intro hno
    have hle := hQmax (Fset x0) (fun u1 u2 h1 h2 h12 => hno ⟨u1, u2, h1, h2, h12⟩)
    omega
  -- Extend F_{x0} to maximal triangle-free S in G
  obtain ⟨S, hF0S, hStf, hSmax⟩ := exists_max_tf_subset G hs (Fset x0) hF0_tf
  have hSO : SubB S O := fun u hu => by
    simp only [O, setCompl, Bool.not_eq_true']
    cases hQu : Q u
    · rfl
    · exfalso
      obtain ⟨u1, u2, h1, h2, h12⟩ := hF0_edge
      exact hStf u u1 u2 hu (hF0S u1 h1) (hF0S u2 h2) (hF0_comp u1 h1 u hQu) (hF0_comp u2 h2 u hQu) h12
  let s := sumW w S
  have hF0_le_s : sumW w (Fset x0) ≤ s := sumW_le_of_sub w hF0S
  have hs_lt_6 : s < 6 * M := htf_bd S hStf
  have hs_lt_4a : s < 4 * M + a := by
    obtain ⟨u, _, h1, _, _⟩ := hF0_edge
    have hu : S u = true := hF0S u h1
    have hm := miss_lt h u
    have h1 := sumW_diff_le_compl w S (nbrB G u)
    have h2 := degIn_add_miss G w S u
    have h3 : degIn G w S u ≤ a := hQmax _ (degIn_indep_of_tf hStf hu)
    omega
  let r := 4 * M + a - s
  have hr_pos : 0 < r := by omega
  have hr_bd : 3 * r < 2 * z := by have := hF_gt x0 hx0O; omega
  have hs_gt_2a : 2 * a < s := by omega
  have hdegS_gt : ∀ u, S u = true → a < degIn G w S u + r := fun u hu => by
    have hm := miss_lt h u
    have h1 := sumW_diff_le_compl w S (nbrB G u)
    have h2 := degIn_add_miss G w S u
    omega
  have hdegS_2a3 : ∀ u, S u = true → 2 * a < 3 * degIn G w S u := fun u hu => by
    have := hdegS_gt u hu; omega
  have hS_comp : ∀ u, S u = true → ∀ q, Q q = true → G q u := fun u hu => by
    refine (hcomplete_iff u).mp ?_
    have hle := ht_le u
    by_cases hlt : t u < a
    · exfalso
      have hmiss_out : sumW w (setDiff Q (nbrB G u)) + sumW w (setDiff S (nbrB G u)) ≤ sumW w (setCompl (nbrB G u)) := by
        have hd := sumW_union_disj w (A := setDiff Q (nbrB G u)) (B := setDiff S (nbrB G u)) (fun x ⟨h1, h2⟩ => by
          simp only [setDiff, Bool.and_eq_true] at h1 h2
          have := hSO x h2.1; simp [O, setCompl, h1.1] at this)
        have hsub : SubB (setUnion (setDiff Q (nbrB G u)) (setDiff S (nbrB G u))) (setCompl (nbrB G u)) :=
          fun x hx => by simp [setUnion, setDiff, setCompl] at hx ⊢; rcases hx with h | h <;> exact h.2
        have := sumW_le_of_sub w hsub; omega
      have hq_miss : sumW w (setDiff Q (nbrB G u)) + t u = a := by
        have := sumW_inter_add_diff w Q (nbrB G u); change t u + _ = a at this; omega
      have hpu := ht_partial_bd u (hSO u hu) hlt
      have hm := miss_lt h u
      have hd := degIn_add_miss G w S u
      have hda : degIn G w S u ≤ a := hQmax _ (degIn_indep_of_tf hStf hu)
      omega
    · omega
  -- Section 5: partition B = O \ S into complete H and partial P
  let B : BSet n := setDiff O S
  let H : BSet n := fun u => B u && decide (t u = a)
  let P : BSet n := fun u => B u && decide (t u < a)
  let U : Fin n → BSet n := fun i => setInter S (nbrB G i)
  let l : Fin n → Nat := fun i => s - sumW w (U i)
  let c3 : Fin n → Nat := fun i => if H i then 3 * a else 12 * M - 3 * a + 2 * t i
  have hHP_part : ∀ i, B i = true → (H i = true ∧ P i = false) ∨ (H i = false ∧ P i = true) := fun i hi => by
    have hle := ht_le i
    by_cases heq : t i = a
    · left; simp [H, P, hi, heq]
    · right; simp [H, P, hi, heq, show t i < a by omega]
  have hU_sub : ∀ i, SubB (U i) S := fun i x hx => by simp [U, setInter] at hx; exact hx.1
  have hl_eq : ∀ i, l i = sumW w (setDiff S (nbrB G i)) := fun i => by
    have hp := degIn_add_miss G w S i
    change sumW w (U i) + sumW w (setDiff S (nbrB G i)) = s at hp
    change s - sumW w (U i) = _; omega
  have hU_edge : ∀ i, B i = true → ∃ u v, U i u = true ∧ U i v = true ∧ G u v := fun i hi => by
    have hiS : S i = false := by simp [B, setDiff] at hi; exact hi.2
    obtain ⟨u, v, hu, hv, huv, hiu, hiv⟩ := hSmax i hiS
    exact ⟨u, v, by simp [U, setInter, nbrB, adjB_iff, hu, hiu],
      by simp [U, setInter, nbrB, adjB_iff, hv, hiv], huv⟩
  -- Equation (11): 3 * gap(uv) + 3 * l_i < c3_i for every edge uv in U_i
  have h11 : ∀ i, B i = true → ∀ u v, U i u = true → U i v = true → G u v →
      3 * (s - degIn G w S u - degIn G w S v) + 3 * l i < c3 i := by
    intro i hi u v hu hv huv
    have hiO : O i = true := by simp [B, setDiff] at hi; exact hi.1
    have huS : S u = true := hU_sub i u hu
    have hvS : S v = true := hU_sub i v hv
    have hiu : G i u := by simp [U, setInter, nbrB, adjB_iff] at hu; exact hu.2
    have hiv : G i v := by simp [U, setInter, nbrB, adjB_iff] at hv; exact hv.2
    let Cuv := commonB G u v
    have hC_lb := common_edge_lb h huv
    have hg_le : s - degIn G w S u - degIn G w S v ≤ sumW w (setCompl (setUnion (nbrB G u) (nbrB G v))) := by
      have h1 := degIn_add_le_of_edge_tf w hStf huS hvS huv
      have h2 := sumW_diff_le_compl w S (setUnion (nbrB G u) (nbrB G v))
      omega
    have hC_part := sumW_inter_add_diff w Cuv Q
    have hCQ_eq : sumW w (setInter Cuv Q) = a := sumW_congr w (fun q => by
      simp only [setInter, Cuv, commonB, nbrB]
      cases hq : Q q
      · simp
      · simp [(adjB_iff G u q).mpr (hs.2 _ _ (hS_comp u huS q hq)),
              (adjB_iff G v q).mpr (hs.2 _ _ (hS_comp v hvS q hq))])
    have hCB_sub : SubB (setDiff Cuv Q) B := fun y hy => by
      simp only [setDiff, Cuv, commonB, setInter, nbrB, Bool.and_eq_true, Bool.not_eq_true', adjB_iff] at hy
      have hyS : S y = false := by
        cases hh : S y; rfl; exact False.elim (hStf u v y huS hvS hh huv hy.1.1 hy.1.2)
      simp [B, O, setDiff, setCompl, hy.2, hyS]
    have hCB_lb : 4 * M + (s - degIn G w S u - degIn G w S v) < a + sumW w (setDiff Cuv Q) := by
      have h1 : 4 * M + sumW w (setCompl (setUnion (nbrB G u) (nbrB G v))) < sumW w Cuv := hC_lb
      have h2 : sumW w (setInter Cuv Q) + sumW w (setDiff Cuv Q) = sumW w Cuv := hC_part
      omega
    have hmiss_i := miss_lt h i
    have hdisj_SB : sumW w (setDiff S (nbrB G i)) + sumW w (setDiff (setDiff Cuv Q) (nbrB G i)) ≤
        sumW w (setCompl (nbrB G i)) - sumW w (setDiff Q (nbrB G i)) := by
      have h1 := sumW_union3_disj w (A := setDiff S (nbrB G i))
        (B := setDiff (setDiff Cuv Q) (nbrB G i)) (C := setDiff Q (nbrB G i))
        (fun y ⟨ha1, hb1⟩ => by
          have haS : S y = true := by simp only [setDiff, Bool.and_eq_true] at ha1; exact ha1.1
          have hbC : setDiff Cuv Q y = true := by
            change (setDiff Cuv Q y && !nbrB G i y) = true at hb1
            exact (Bool.and_eq_true _ _ |>.mp hb1).1
          have := hCB_sub y hbC; simp [B, setDiff, haS] at this)
        (fun y ⟨ha1, hc1⟩ => by
          simp only [setDiff, Bool.and_eq_true] at ha1 hc1
          have := hSO y ha1.1; simp [O, setCompl, hc1.1] at this)
        (fun y ⟨hb1, hc1⟩ => by
          have hcQ : Q y = true := by simp only [setDiff, Bool.and_eq_true] at hc1; exact hc1.1
          simp only [setDiff, Bool.and_eq_true, Bool.not_eq_true', hcQ] at hb1
          exact Bool.noConfusion hb1.1.2)
      have hsub : SubB (setUnion (setUnion (setDiff S (nbrB G i)) (setDiff (setDiff Cuv Q) (nbrB G i)))
          (setDiff Q (nbrB G i))) (setCompl (nbrB G i)) := fun y hy => by
        simp only [setUnion, setDiff, setCompl, Bool.or_eq_true, Bool.and_eq_true] at hy ⊢
        rcases hy with (h1 | h2) | h3
        · exact h1.2
        · exact h2.2
        · exact h3.2
      have hle := sumW_le_of_sub w hsub; omega
    have hQ_miss_i : sumW w (setDiff Q (nbrB G i)) + t i = a := by
      have := sumW_inter_add_diff w Q (nbrB G i); change t i + _ = a at this; omega
    have hl_i := hl_eq i
    by_cases hHi : H i = true
    · have hti_a : t i = a := by simp [H] at hHi; exact hHi.2
      have hno_edge_CB : ∀ y, setDiff Cuv Q y = true → ¬ G i y := fun y hy hiy => by
        have hyO : O y = true := by have := hCB_sub y hy; simp [B, setDiff] at this; exact this.1
        obtain ⟨q, hq, _⟩ := exists_mem_pos_of_sumW_pos w (ht_pos y hyO)
        simp only [Z, setInter, nbrB, Bool.and_eq_true, adjB_iff] at hq
        have hqi : G q i := (hcomplete_iff i).mp hti_a q hq.1
        simp only [setDiff, Cuv, commonB, setInter, nbrB, Bool.and_eq_true, adjB_iff] at hy
        exact hk5 q i y u v hqi (hs.2 _ _ hq.2) (hS_comp u huS q hq.1) (hS_comp v hvS q hq.1)
          hiy hiu hiv (hs.2 _ _ hy.1.1) (hs.2 _ _ hy.1.2) huv
      have hCB_eq : sumW w (setDiff (setDiff Cuv Q) (nbrB G i)) = sumW w (setDiff Cuv Q) :=
        sumW_congr w (fun y => by
          change (setDiff Cuv Q y && !nbrB G i y) = setDiff Cuv Q y
          cases hy : setDiff Cuv Q y
          · simp
          · simp only [Bool.true_and, nbrB, Bool.not_eq_true']
            exact (adjB_false_iff G i y).mpr (hno_edge_CB y hy))
      simp only [c3, hHi, ↓reduceIte]; omega
    · have hHf : H i = false := by cases hh : H i <;> simp_all
      have hsub_M : SubB (setInter (setDiff Cuv Q) (nbrB G i)) (Mset i) := fun y hy => by
        simp only [setInter, nbrB, Bool.and_eq_true, adjB_iff] at hy
        have hyB : B y = true := hCB_sub y hy.1
        have hyO : O y = true := by simp [B, setDiff] at hyB; exact hyB.1
        have hnr : ¬ IsRed G Q i y := fun ⟨_, q, hq, hqi, hqy⟩ => by
          simp only [setDiff, Cuv, commonB, setInter, nbrB, Bool.and_eq_true, adjB_iff] at hy
          exact hk5 q i y u v hqi hqy (hS_comp u huS q hq) (hS_comp v hvS q hq)
            hy.2 hiu hiv (hs.2 _ _ hy.1.1.1) (hs.2 _ _ hy.1.1.2) huv
        have hle_a : t i + t y ≤ a := by
          by_cases hgt : a < t i + t y
          · exact False.elim (hnr ((hred_iff i y hiO hyO hy.2).mpr hgt))
          · omega
        simp [Mset, hyO, (adjB_iff G i y).mpr hy.2, hle_a]
      have hCB_split := sumW_inter_add_diff w (setDiff Cuv Q) (nbrB G i)
      have hM_le := sumW_le_of_sub w hsub_M
      have hM_i := hM_lt i hiO
      simp only [c3, hHf, Bool.false_eq_true, ↓reduceIte]; omega
  -- Equation (12)
  have h12_H : ∀ i, H i = true → l i < a := fun i hi => by
    have hiB : B i = true := by simp [H] at hi; exact hi.1
    obtain ⟨u, v, hu, hv, huv⟩ := hU_edge i hiB
    have hbd := h11 i hiB u v hu hv huv
    have hdu : degIn G w S u ≤ a := hQmax _ (degIn_indep_of_tf hStf (hU_sub i u hu))
    have hdv : degIn G w S v ≤ a := hQmax _ (degIn_indep_of_tf hStf (hU_sub i v hv))
    have hdd := degIn_add_le_of_edge_tf w hStf (hU_sub i u hu) (hU_sub i v hv) huv
    simp only [c3, hi, ↓reduceIte] at hbd; omega
  have h12_P : ∀ i, P i = true → 3 * l i < 2 * a ∧ c3 i + a + 3 * r < 12 * M := fun i hi => by
    have hiB : B i = true := by simp [P] at hi; exact hi.1
    have hiO : O i = true := by simp [B, setDiff] at hiB; exact hiB.1
    have hti_lt : t i < a := by simp [P] at hi; exact hi.2
    have hHf : H i = false := by simp [H]; intro _ heq; omega
    obtain ⟨u, v, hu, hv, huv⟩ := hU_edge i hiB
    have hbd := h11 i hiB u v hu hv huv
    have hdu : degIn G w S u ≤ a := hQmax _ (degIn_indep_of_tf hStf (hU_sub i u hu))
    have hdv : degIn G w S v ≤ a := hQmax _ (degIn_indep_of_tf hStf (hU_sub i v hv))
    have hdd := degIn_add_le_of_edge_tf w hStf (hU_sub i u hu) (hU_sub i v hv) huv
    have htp := ht_partial_bd i hiO hti_lt
    simp only [c3, hHf, Bool.false_eq_true, ↓reduceIte] at hbd ⊢; omega
  -- No red edge in B meets P
  have hno_red_P : ∀ p h0, P p = true → B h0 = true → ¬ IsRed G Q p h0 := by
    intro p h0 hp hh0 ⟨hph, q, hq, hqp, hqh⟩
    have hpB : B p = true := by simp [P] at hp; exact hp.1
    have hUph_ind : IsIndep G (setInter (U p) (U h0)) := fun u v hu hv huv => by
      simp only [setInter, U, nbrB, Bool.and_eq_true, adjB_iff] at hu hv
      exact hk5 q p h0 u v hqp hqh (hS_comp u hu.1.1 q hq) (hS_comp v hv.1.1 q hq)
        hph hu.1.2 hv.1.2 hu.2.2 hv.2.2 huv
    have hinc := sumW_union_add_inter w (U p) (U h0)
    have hUle : sumW w (setUnion (U p) (U h0)) ≤ s :=
      sumW_le_of_sub w (fun x hx => by simp [setUnion] at hx; rcases hx with h | h; exact hU_sub p x h; exact hU_sub h0 x h)
    have hind_le : sumW w (setInter (U p) (U h0)) ≤ a := hQmax _ hUph_ind
    have hp_eq := degIn_add_miss G w S p; have hh_eq := degIn_add_miss G w S h0
    have hlp_eq := hl_eq p; have hlh_eq := hl_eq h0
    have hp12 := h12_P p hp
    have hlh_lt : l h0 < a := by
      rcases hHP_part h0 hh0 with ⟨hHh, _⟩ | ⟨_, hPh⟩
      · exact h12_H h0 hHh
      · have := (h12_P h0 hPh).1; omega
    have hch_le : c3 h0 ≤ 3 * a := by
      rcases hHP_part h0 hh0 with ⟨hHh, _⟩ | ⟨hHf, hPh⟩
      · simp only [c3, hHh, ↓reduceIte]; omega
      · have hp2 := h12_P h0 hPh
        have hl_p_eq := hl_eq p; have hl_h_eq := hl_eq h0
        have hp_eq := degIn_add_miss G w S p; have hh_eq := degIn_add_miss G w S h0
        change sumW w (U p) + sumW w (setDiff S (nbrB G p)) = s at hp_eq
        change sumW w (U h0) + sumW w (setDiff S (nbrB G h0)) = s at hh_eq
        have hsum_l : 3 * (4 * M - r) < 4 * a := by
          have := hp12.1; have := hp2.1; omega
        simp only [c3, hHf, Bool.false_eq_true, ↓reduceIte] at hp2 ⊢; omega
    have hdiffU : ∀ x, sumW w (setDiff S (U x)) = l x := fun x =>
      (sumW_congr w (fun y => by simp only [U, setDiff, setInter]; cases S y <;> cases nbrB G x y <;> rfl)).trans (hl_eq x).symm
    have hcor := two_subsets_cor hs hwp hQmax hStf hs_gt_2a hdegS_2a3
      (hU_sub p) (hU_sub h0) (by rw [hdiffU p]; exact hp12.1) (by rw [hdiffU h0]; exact hlh_lt) hUph_ind
      (FU := c3 p - 3 * l p) (FW := c3 h0 - 3 * l h0)
      (fun u v hu hv huv => by have := h11 p hpB u v hu hv huv; omega)
      (fun u v hu hv huv => by have := h11 h0 hh0 u v hu hv huv; omega)
    have h1_p : 3 * l p ≤ c3 p := by
      obtain ⟨u, v, hu, hv, huv⟩ := hU_edge p hpB; have := h11 p hpB u v hu hv huv; omega
    have h1_h : 3 * l h0 ≤ c3 h0 := by
      obtain ⟨u, v, hu, hv, huv⟩ := hU_edge h0 hh0; have := h11 h0 hh0 u v hu hv huv; omega
    rw [hdiffU p, hdiffU h0] at hcor
    omega
  -- P is triangle-free (and hence Q ∪ P is triangle-free)
  have hP_tf : TriangleFreeOn G (fun u => P u = true) := by
    intro i j k hi hj hk hij hik hjk
    have hiB : B i = true := by simp [P] at hi; exact hi.1
    have hjB : B j = true := by simp [P] at hj; exact hj.1
    have hkB : B k = true := by simp [P] at hk; exact hk.1
    have hti_lt : t i < a := by simp [P] at hi; exact hi.2
    have htj_lt : t j < a := by simp [P] at hj; exact hj.2
    have htk_lt : t k < a := by simp [P] at hk; exact hk.2
    have hHif : H i = false := by simp [H]; intro _ heq; omega
    have hHjf : H j = false := by simp [H]; intro _ heq; omega
    have hHkf : H k = false := by simp [H]; intro _ heq; omega
    have hnr_ij : ¬ IsRed G Q i j := hno_red_P i j hi hjB
    have hnr_ik : ¬ IsRed G Q i k := hno_red_P i k hi hkB
    have hnr_jk : ¬ IsRed G Q j k := hno_red_P j k hj hkB
    have hZ_sum : t i + t j + t k ≤ a := by
      have hdisj : ∀ (u v : Fin n), G u v → ¬ IsRed G Q u v → ∀ q, ¬ (Z u q = true ∧ Z v q = true) :=
        fun u v huv hnr q ⟨h1, h2⟩ => by
          simp only [Z, setInter, nbrB, Bool.and_eq_true, adjB_iff] at h1 h2
          exact hnr ⟨huv, q, h1.1, hs.2 _ _ h1.2, hs.2 _ _ h2.2⟩
      have hd := sumW_union3_disj w (hdisj i j hij hnr_ij) (hdisj i k hik hnr_ik) (hdisj j k hjk hnr_jk)
      have hsub := sumW_le_of_sub w (A := setUnion (setUnion (Z i) (Z j)) (Z k)) (B := Q)
        (fun q hq => by simp [setUnion, Z, setInter] at hq; rcases hq with (h | h) | h <;> exact h.1)
      change sumW w (setUnion (setUnion (Z i) (Z j)) (Z k)) = t i + t j + t k at hd; omega
    have hzi : z ≤ t i := hx0_min i (by simp [B, setDiff] at hiB; exact hiB.1)
    have hzj : z ≤ t j := hx0_min j (by simp [B, setDiff] at hjB; exact hjB.1)
    have hzk : z ≤ t k := hx0_min k (by simp [B, setDiff] at hkB; exact hkB.1)
    have hUijk_ind : IsIndep G (setInter (U i) (setInter (U j) (U k))) := fun u v hu hv huv => by
      simp only [setInter, U, nbrB, Bool.and_eq_true, adjB_iff] at hu hv
      exact hk5 i j k u v hij hik hu.1.2 hv.1.2 hjk hu.2.1.2 hv.2.1.2 hu.2.2.2 hv.2.2.2 huv
    have hli_eq := hl_eq i; have hlj_eq := hl_eq j; have hlk_eq := hl_eq k
    have hW_miss : sumW w (setDiff S (setInter (U j) (U k))) ≤ l j + l k := by
      have hsub : SubB (setDiff S (setInter (U j) (U k)))
          (setUnion (setDiff S (nbrB G j)) (setDiff S (nbrB G k))) := fun x hx => by
        simp only [setDiff, setInter, U, setUnion, nbrB, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at hx ⊢
        cases h1 : adjB G j x
        · exact Or.inl ⟨hx.1, by simp⟩
        · cases h2 : adjB G k x
          · exact Or.inr ⟨hx.1, by simp⟩
          · simp [hx.1, h1, h2] at hx
      have h1 := sumW_le_of_sub w hsub
      have h2 := sumW_le_union_add w (setDiff S (nbrB G j)) (setDiff S (nbrB G k))
      omega
    have hUijk_lb : s ≤ a + l i + l j + l k := by
      have hcov : SubB S (setUnion (setInter (U i) (setInter (U j) (U k)))
          (setUnion (setDiff S (nbrB G i)) (setUnion (setDiff S (nbrB G j)) (setDiff S (nbrB G k))))) :=
        fun x hx => by
          simp only [setUnion, setInter, U, setDiff, nbrB, Bool.or_eq_true, Bool.and_eq_true]
          cases h1 : adjB G i x
          · exact Or.inr (Or.inl ⟨hx, by simp⟩)
          · cases h2 : adjB G j x
            · exact Or.inr (Or.inr (Or.inl ⟨hx, by simp⟩))
            · cases h3 : adjB G k x
              · exact Or.inr (Or.inr (Or.inr ⟨hx, by simp⟩))
              · exact Or.inl ⟨⟨hx, rfl⟩, ⟨hx, rfl⟩, ⟨hx, rfl⟩⟩
      have h1 := sumW_le_of_sub w hcov
      have hu1 := sumW_le_union_add w (setInter (U i) (setInter (U j) (U k)))
        (setUnion (setDiff S (nbrB G i)) (setUnion (setDiff S (nbrB G j)) (setDiff S (nbrB G k))))
      have hu2 := sumW_le_union_add w (setDiff S (nbrB G i))
        (setUnion (setDiff S (nbrB G j)) (setDiff S (nbrB G k)))
      have hu3 := sumW_le_union_add w (setDiff S (nbrB G j)) (setDiff S (nbrB G k))
      have ha_bd := hQmax _ hUijk_ind
      omega
    have hl_bd : ∀ u, P u = true → 3 * l u < 3 * r + 2 * t u := fun u hu => by
      have huB : B u = true := by simp [P] at hu; exact hu.1
      have htu : t u < a := by simp [P] at hu; exact hu.2
      have hHu : H u = false := by simp [H]; intro _ heq; omega
      obtain ⟨x1, x2, hx1, hx2, hx12⟩ := hU_edge u huB
      have hbd := h11 u huB x1 x2 hx1 hx2 hx12
      have hd1 : degIn G w S x1 ≤ a := hQmax _ (degIn_indep_of_tf hStf (hU_sub u x1 hx1))
      have hd2 : degIn G w S x2 ≤ a := hQmax _ (degIn_indep_of_tf hStf (hU_sub u x2 hx2))
      have hdd := degIn_add_le_of_edge_tf w hStf (hU_sub u x1 hx1) (hU_sub u x2 hx2) hx12
      simp only [c3, hHu, Bool.false_eq_true, ↓reduceIte] at hbd; omega
    have hli_b := hl_bd i hi; have hlj_b := hl_bd j hj; have hlk_b := hl_bd k hk
    have h12i := h12_P i hi
    have h1_i : 3 * l i ≤ c3 i := by
      obtain ⟨u, v, hu, hv, huv⟩ := hU_edge i hiB; have := h11 i hiB u v hu hv huv; omega
    have h1_j : 3 * l j ≤ c3 j := by
      obtain ⟨u, v, hu, hv, huv⟩ := hU_edge j hjB; have := h11 j hjB u v hu hv huv; omega
    have hdiffU_i : sumW w (setDiff S (U i)) = l i :=
      (sumW_congr w (fun y => by simp only [U, setDiff, setInter]; cases S y <;> cases nbrB G i y <;> rfl)).trans (hl_eq i).symm
    have hcor := two_subsets_cor hs hwp hQmax hStf hs_gt_2a hdegS_2a3
      (hU_sub i) (fun x hx => hU_sub j x (by simp [setInter] at hx; exact hx.1))
      (by rw [hdiffU_i]; exact h12i.1)
      (by omega)
      hUijk_ind
      (FU := c3 i - 3 * l i) (FW := c3 j - 3 * l j)
      (fun u v hu hv huv => by have := h11 i hiB u v hu hv huv; omega)
      (fun u v hu hv huv => by
        simp only [setInter] at hu hv
        have := h11 j hjB u v (by simp at hu; exact hu.1) (by simp at hv; exact hv.1) huv; omega)
    simp only [c3, hHif, hHjf, Bool.false_eq_true, ↓reduceIte] at hcor h1_i h1_j
    rw [hdiffU_i] at hcor
    omega
  have hQP_tf : TriangleFreeOn G (fun u => setUnion Q P u = true) := by
    intro u1 u2 u3 h1 h2 h3 h12 h13 h23
    simp only [setUnion, Bool.or_eq_true] at h1 h2 h3
    rcases h1 with h1Q | h1P <;> rcases h2 with h2Q | h2P <;> rcases h3 with h3Q | h3P
    · exact hQind u1 u2 h1Q h2Q h12
    · exact hQind u1 u2 h1Q h2Q h12
    · exact hQind u1 u3 h1Q h3Q h13
    · exact hno_red_P u2 u3 h2P (by simp [P] at h3P; exact h3P.1) ⟨h23, u1, h1Q, h12, h13⟩
    · exact hQind u2 u3 h2Q h3Q h23
    · exact hno_red_P u1 u3 h1P (by simp [P] at h3P; exact h3P.1) ⟨h13, u2, h2Q, hs.2 _ _ h12, h23⟩
    · exact hno_red_P u1 u2 h1P (by simp [P] at h2P; exact h2P.1) ⟨h12, u3, h3Q, hs.2 _ _ h13, hs.2 _ _ h23⟩
    · exact hP_tf u1 u2 u3 h1P h2P h3P h12 h13 h23
  -- Section 6: weighted K_4-free graph on (S ∪ H) ∪ {w*}
  have hSH_comp : ∀ u, setUnion S H u = true → ∀ q, Q q = true → G q u := fun u hu q hq => by
    simp only [setUnion, Bool.or_eq_true] at hu
    rcases hu with huS | huH
    · exact hS_comp u huS q hq
    · simp only [H, Bool.and_eq_true, decide_eq_true_eq] at huH
      exact (hcomplete_iff u).mp huH.2 q hq
  have hSH_k4 : K4FreeOn G (fun u => setUnion S H u = true) := fun u1 u2 u3 u4 h1 h2 h3 h4 e12 e13 e14 e23 e24 e34 => by
    obtain ⟨q, hq⟩ := hQne
    exact hk5 q u1 u2 u3 u4 (hSH_comp u1 h1 q hq) (hSH_comp u2 h2 q hq) (hSH_comp u3 h3 q hq)
      (hSH_comp u4 h4 q hq) e12 e13 e14 e23 e24 e34
  have hSH_lt : sumW w (setUnion S H) < 9 * M := hk4_bd (setUnion S H) hSH_k4
  have hQSHP_sum : a + sumW w (setUnion S H) + sumW w P = 12 * M := by
    have hdisj_SH_P : ∀ u, ¬ (setUnion S H u = true ∧ P u = true) := fun u ⟨h1, h2⟩ => by
      simp only [setUnion, Bool.or_eq_true] at h1
      simp only [P, B, setDiff, Bool.and_eq_true, decide_eq_true_eq] at h2
      rcases h1 with hS | hH
      · rw [hS] at h2; cases h2.1.2
      · simp only [H, Bool.and_eq_true, decide_eq_true_eq] at hH; omega
    have hdisj_Q : ∀ u, ¬ (Q u = true ∧ setUnion (setUnion S H) P u = true) := fun u ⟨hQ, h1⟩ => by
      simp only [setUnion, Bool.or_eq_true] at h1
      rcases h1 with (hS | hH) | hP
      · have := hSO u hS; simp [O, setCompl, hQ] at this
      · simp [H, B, O, setDiff, setCompl, hQ] at hH
      · simp [P, B, O, setDiff, setCompl, hQ] at hP
    have h1 := sumW_union_disj w hdisj_Q
    have h2 := sumW_union_disj w hdisj_SH_P
    have hall : sumW w (setUnion Q (setUnion (setUnion S H) P)) = 12 * M := by
      rw [← htot, ← sumW_all w]
      refine sumW_congr w (fun u => ?_)
      simp only [allB, setUnion, Bool.or_eq_true]
      cases hQu : Q u
      · have hOu : O u = true := by simp [O, setCompl, hQu]
        cases hSu : S u
        · have hBu : B u = true := by simp [B, setDiff, hOu, hSu]
          rcases hHP_part u hBu with ⟨hH, _⟩ | ⟨_, hP⟩
          · simp [hH]
          · simp [hP]
        · simp
      · simp
    omega
  let b := 9 * M - sumW w (setUnion S H)
  have hb_pos : 0 < b := by omega
  have hb_lt_P : b < sumW w P := by omega
  have hQP_lt : a + sumW w P < 6 * M := by
    have hd := sumW_union_disj w (A := Q) (B := P) (fun u ⟨h1, h2⟩ => by
      simp [P, B, O, setDiff, setCompl, h1] at h2)
    have hlt := htf_bd (setUnion Q P) hQP_tf
    omega
  -- Construct Gstar on Fin (n + 1) with new vertex wnew = Fin.last n of weight b
  let wnew : Fin (n + 1) := Fin.last n
  let Gstar : Rel (n + 1) := fun u v =>
    if hu : u.val < n then
      if hv : v.val < n then G ⟨u.val, hu⟩ ⟨v.val, hv⟩
      else S ⟨u.val, hu⟩ = true
    else
      if hv : v.val < n then S ⟨v.val, hv⟩ = true
      else False
  let wstar : Fin (n + 1) → Nat := fun u =>
    if hu : u.val < n then
      if setUnion S H ⟨u.val, hu⟩ then w ⟨u.val, hu⟩ else 0
    else b
  have hGs : Simple Gstar := ⟨fun u hu => by
    unfold Gstar at hu
    by_cases h1 : u.val < n
    · simp only [h1, ↓reduceDIte] at hu; exact hs.1 _ hu
    · simp only [h1, ↓reduceDIte] at hu,
    fun u v huv => by
      unfold Gstar at huv ⊢
      by_cases h1 : u.val < n <;> by_cases h2 : v.val < n <;>
        simp only [h1, h2, ↓reduceDIte] at huv ⊢
      · exact hs.2 _ _ huv
      · exact huv
      · exact huv⟩
  have hwstar_tot : totalW wstar = 9 * M := by
    have hsum_cast : ∀ (f : Fin (n + 1) → Nat),
        ((List.finRange (n + 1)).map f).sum = ((List.finRange n).map (fun i => f i.castSucc)).sum + f (Fin.last n) := by
      intro f
      rw [List.finRange_succ_last, List.map_append, List.sum_append, List.map_map, List.map_singleton, List.sum_singleton]
      rfl
    unfold totalW
    rw [hsum_cast]
    have h1 : ((List.finRange n).map (fun i => wstar i.castSucc)).sum = sumW w (setUnion S H) := by
      unfold sumW
      congr 1; apply List.map_congr_left; intro i _
      simp only [wstar, Fin.val_castSucc, i.isLt, ↓reduceDIte]
    have h2 : wstar (Fin.last n) = b := by simp [wstar, Fin.val_last]
    rw [h1, h2]; omega
  have hK4_star : ∀ u1 u2 u3 u4, 0 < wstar u1 → 0 < wstar u2 → 0 < wstar u3 → 0 < wstar u4 →
      Gstar u1 u2 → Gstar u1 u3 → Gstar u1 u4 → Gstar u2 u3 → Gstar u2 u4 → Gstar u3 u4 → False := by
    intro u1 u2 u3 u4 hw1 hw2 hw3 hw4 e12 e13 e14 e23 e24 e34
    have hmem : ∀ u : Fin (n + 1), 0 < wstar u → (hu : u.val < n) → setUnion S H ⟨u.val, hu⟩ = true := by
      intro u hwu hu; unfold wstar at hwu; simp only [hu, ↓reduceDIte] at hwu
      cases hh : setUnion S H ⟨u.val, hu⟩ <;> simp [hh] at hwu ⊢
    by_cases h1 : u1.val < n <;> by_cases h2 : u2.val < n <;>
    by_cases h3 : u3.val < n <;> by_cases h4 : u4.val < n
    · simp only [Gstar, h1, h2, h3, h4, ↓reduceDIte] at e12 e13 e14 e23 e24 e34
      exact hSH_k4 ⟨u1.val, h1⟩ ⟨u2.val, h2⟩ ⟨u3.val, h3⟩ ⟨u4.val, h4⟩
        (hmem u1 hw1 h1) (hmem u2 hw2 h2) (hmem u3 hw3 h3) (hmem u4 hw4 h4)
        e12 e13 e14 e23 e24 e34
    · simp only [Gstar, h1, h2, h3, h4, ↓reduceDIte] at e12 e13 e14 e23 e24 e34
      exact hStf _ _ _ e14 e24 e34 e12 e13 e23
    · simp only [Gstar, h1, h2, h3, h4, ↓reduceDIte] at e12 e13 e14 e23 e24 e34
      exact hStf _ _ _ e13 e23 e34 e12 e14 e24
    · simp only [Gstar, h3, h4, ↓reduceDIte] at e34
    · simp only [Gstar, h1, h2, h3, h4, ↓reduceDIte] at e12 e13 e14 e23 e24 e34
      exact hStf _ _ _ e12 e23 e24 e13 e14 e34
    · simp only [Gstar, h2, h4, ↓reduceDIte] at e24
    · simp only [Gstar, h2, h3, ↓reduceDIte] at e23
    · simp only [Gstar, h2, h3, ↓reduceDIte] at e23
    · simp only [Gstar, h1, h2, h3, h4, ↓reduceDIte] at e12 e13 e14 e23 e24 e34
      exact hStf _ _ _ e12 e13 e14 e23 e24 e34
    · simp only [Gstar, h1, h4, ↓reduceDIte] at e14
    · simp only [Gstar, h1, h3, ↓reduceDIte] at e13
    · simp only [Gstar, h1, h3, ↓reduceDIte] at e13
    · simp only [Gstar, h1, h2, ↓reduceDIte] at e12
    · simp only [Gstar, h1, h2, ↓reduceDIte] at e12
    · simp only [Gstar, h1, h2, ↓reduceDIte] at e12
    · simp only [Gstar, h1, h2, ↓reduceDIte] at e12
  obtain ⟨X0, Y0, hE0, hsc0⟩ := rank3_weighted Gstar hGs wstar (by omega) hK4_star
  -- Swap sides so sumW wstar X >= sumW wstar Y
  have hsym_pair : ∃ X1 Y1 : BSet (n + 1), Eligible Gstar wstar X1 Y1 ∧
      sumW wstar Y1 ≤ sumW wstar X1 ∧ 12 * M ≤ 3 * sumW wstar X1 + sumW wstar Y1 := by
    by_cases hge : sumW wstar Y0 ≤ sumW wstar X0
    · exact ⟨X0, Y0, hE0, hge, by omega⟩
    · refine ⟨Y0, X0, ⟨hE0.2.1, hE0.1, hE0.2.2.2.1, hE0.2.2.1,
        fun x y hx hy hxy => hE0.2.2.2.2 y x hy hx (hGs.2 _ _ hxy)⟩, by omega, by omega⟩
  obtain ⟨X1, Y1, ⟨hX1p, hY1p, hX1ne, hY1ne, hno1⟩, hXYge, hsc1⟩ := hsym_pair
  let Xold : BSet n := fun u => X1 u.castSucc
  let Yold : BSet n := fun u => Y1 u.castSucc
  have hsub_SH : ∀ (Z1 : BSet (n + 1)), (∀ v, Z1 v = true → 0 < wstar v) →
      SubB (fun u : Fin n => Z1 u.castSucc) (setUnion S H) := fun Z1 hZp u hu => by
    have hp := hZp u.castSucc hu
    unfold wstar at hp; simp only [Fin.val_castSucc, u.isLt, ↓reduceDIte] at hp
    cases hh : setUnion S H u <;> simp [hh] at hp ⊢
  have hsum_split : ∀ (Z1 : BSet (n + 1)), (∀ v, Z1 v = true → 0 < wstar v) →
      sumW wstar Z1 = sumW w (fun u : Fin n => Z1 u.castSucc) + (if Z1 wnew then b else 0) := fun Z1 hZp => by
    unfold sumW
    rw [List.finRange_succ_last, List.map_append, List.sum_append, List.map_map, List.map_singleton, List.sum_singleton]
    have h1 : ((List.finRange n).map (fun i => if Z1 i.castSucc then wstar i.castSucc else 0)).sum =
        ((List.finRange n).map (fun i => if Z1 i.castSucc then w i else 0)).sum := by
      congr 1; apply List.map_congr_left; intro i _
      cases hZi : Z1 i.castSucc
      · simp
      · have hSH : setUnion S H i = true := hsub_SH Z1 hZp i hZi
        simp only [wstar, Fin.val_castSucc, i.isLt, ↓reduceDIte, hSH, ↓reduceIte]
    simp only [wstar, wnew, Fin.val_last, Nat.lt_irrefl, ↓reduceDIte] at *
    exact congrArg (· + _) h1
  have hXold_SH : SubB Xold (setUnion S H) := hsub_SH X1 hX1p
  have hYold_SH : SubB Yold (setUnion S H) := hsub_SH Y1 hY1p
  have hno_old : NoEdgeBetween G Xold Yold := fun u v hu hv huv =>
    hno1 u.castSucc v.castSucc hu hv (by simp [Gstar, Fin.val_castSucc, u.isLt, v.isLt, huv])
  have hP_ne : NonemptyB P := exists_mem_pos_of_sumW_pos w (by omega) |> fun ⟨p, hp, _⟩ => ⟨p, hp⟩
  have hdisj_HP : ∀ u, ¬ (H u = true ∧ P u = true) := fun u ⟨h1, h2⟩ => by
    simp only [H, P, Bool.and_eq_true, decide_eq_true_eq] at h1 h2; omega
  have hH_no_P : ∀ u v, H u = true → P v = true → ¬ G u v := fun u v hu hv huv => by
    have hvB : B v = true := by simp [P] at hv; exact hv.1
    have huB : B u = true := by simp [H] at hu; exact hu.1
    have huO : O u = true := by simp [B, setDiff] at huB; exact huB.1
    have htu : t u = a := by simp [H] at hu; exact hu.2
    obtain ⟨q, hq, _⟩ := exists_mem_pos_of_sumW_pos w (ht_pos v (by simp [B, setDiff] at hvB; exact hvB.1))
    simp only [Z, setInter, nbrB, Bool.and_eq_true, adjB_iff] at hq
    exact hno_red_P v u hv huB ⟨hs.2 _ _ huv, q, hq.1, hs.2 _ _ hq.2, (hcomplete_iff u).mp htu q hq.1⟩
  cases hXw : X1 wnew <;> cases hYw : Y1 wnew
  · -- Neither contains wnew
    have hXne : NonemptyB Xold := by
      obtain ⟨v, hv⟩ := hX1ne
      by_cases hlt : v.val < n
      · exact ⟨⟨v.val, hlt⟩, by simpa [Xold] using hv⟩
      · have : v = wnew := Fin.ext (by simp [wnew]; omega)
        rw [this, hXw] at hv; cases hv
    have hYne : NonemptyB Yold := by
      obtain ⟨v, hv⟩ := hY1ne
      by_cases hlt : v.val < n
      · exact ⟨⟨v.val, hlt⟩, by simpa [Yold] using hv⟩
      · have : v = wnew := Fin.ext (by simp [wnew]; omega)
        rw [this, hYw] at hv; cases hv
    have hlt := h.2.2.2.2.2 Xold Yold ⟨fun u _ => hwp u, fun u _ => hwp u, hXne, hYne, hno_old⟩
    have hXs := hsum_split X1 hX1p; have hYs := hsum_split Y1 hY1p
    change sumW wstar X1 = sumW w Xold + (if X1 wnew then b else 0) at hXs
    change sumW wstar Y1 = sumW w Yold + (if Y1 wnew then b else 0) at hYs
    simp [hXw, hYw] at hXs hYs; omega
  · -- Only Y1 contains wnew: Xold ⊆ H, replace wnew by P
    have hXold_H : SubB Xold H := fun u hu => by
      have hSH := hXold_SH u hu
      have hS0 : S u = false := by
        cases hh : S u; rfl
        exact False.elim (hno1 u.castSucc wnew hu hYw (by simp [Gstar, wnew, Fin.val_last, Fin.val_castSucc, u.isLt, hh]))
      simp [setUnion, hS0] at hSH; exact hSH
    have hXne : NonemptyB Xold := by
      obtain ⟨v, hv⟩ := hX1ne
      by_cases hlt : v.val < n
      · exact ⟨⟨v.val, hlt⟩, by simpa [Xold] using hv⟩
      · have : v = wnew := Fin.ext (by simp [wnew]; omega)
        rw [this, hXw] at hv; cases hv
    have hE : Eligible G w Xold (setUnion Yold P) :=
      ⟨fun u _ => hwp u, fun u _ => hwp u, hXne, let ⟨p, hp⟩ := hP_ne; ⟨p, by simp [setUnion, hp]⟩,
       fun u v hu hv huv => by
         simp only [setUnion, Bool.or_eq_true] at hv
         rcases hv with hvY | hvP
         · exact hno_old u v hu hvY huv
         · exact hH_no_P u v (hXold_H u hu) hvP huv⟩
    have hlt := h.2.2.2.2.2 _ _ hE
    have hdisj_YP : ∀ u, ¬ (Yold u = true ∧ P u = true) := fun u ⟨h1, h2⟩ => by
      have hSH := hYold_SH u h1
      simp only [setUnion, Bool.or_eq_true] at hSH
      rcases hSH with hS | hH
      · simp [P, B, setDiff, hS] at h2
      · exact hdisj_HP u ⟨hH, h2⟩
    have hYP_sum := sumW_union_disj w hdisj_YP
    have hXs := hsum_split X1 hX1p; have hYs := hsum_split Y1 hY1p
    change sumW wstar X1 = sumW w Xold + (if X1 wnew then b else 0) at hXs
    change sumW wstar Y1 = sumW w Yold + (if Y1 wnew then b else 0) at hYs
    simp [hXw, hYw] at hXs hYs; omega
  · -- Only X1 contains wnew: Yold ⊆ H, replace wnew by P
    have hYold_H : SubB Yold H := fun u hu => by
      have hSH := hYold_SH u hu
      have hS0 : S u = false := by
        cases hh : S u; rfl
        exact False.elim (hno1 wnew u.castSucc hXw hu (by simp [Gstar, wnew, Fin.val_last, Fin.val_castSucc, u.isLt, hh]))
      simp [setUnion, hS0] at hSH; exact hSH
    have hYne : NonemptyB Yold := by
      obtain ⟨v, hv⟩ := hY1ne
      by_cases hlt : v.val < n
      · exact ⟨⟨v.val, hlt⟩, by simpa [Yold] using hv⟩
      · have : v = wnew := Fin.ext (by simp [wnew]; omega)
        rw [this, hYw] at hv; cases hv
    have hE : Eligible G w (setUnion Xold P) Yold :=
      ⟨fun u _ => hwp u, fun u _ => hwp u, let ⟨p, hp⟩ := hP_ne; ⟨p, by simp [setUnion, hp]⟩, hYne,
       fun u v hu hv huv => by
         simp only [setUnion, Bool.or_eq_true] at hu
         rcases hu with huX | huP
         · exact hno_old u v huX hv huv
         · exact hH_no_P v u (hYold_H v hv) huP (hs.2 _ _ huv)⟩
    have hlt := h.2.2.2.2.2 _ _ hE
    have hdisj_XP : ∀ u, ¬ (Xold u = true ∧ P u = true) := fun u ⟨h1, h2⟩ => by
      have hSH := hXold_SH u h1
      simp only [setUnion, Bool.or_eq_true] at hSH
      rcases hSH with hS | hH
      · simp [P, B, setDiff, hS] at h2
      · exact hdisj_HP u ⟨hH, h2⟩
    have hXP_sum := sumW_union_disj w hdisj_XP
    have hXs := hsum_split X1 hX1p; have hYs := hsum_split Y1 hY1p
    change sumW wstar X1 = sumW w Xold + (if X1 wnew then b else 0) at hXs
    change sumW wstar Y1 = sumW w Yold + (if Y1 wnew then b else 0) at hYs
    simp [hXw, hYw] at hXs hYs; omega
  · -- Both contain wnew: Xold, Yold ⊆ H
    have hXold_H : SubB Xold H := fun u hu => by
      have hSH := hXold_SH u hu
      have hS0 : S u = false := by
        cases hh : S u; rfl
        exact False.elim (hno1 u.castSucc wnew hu hYw (by simp [Gstar, wnew, Fin.val_last, Fin.val_castSucc, u.isLt, hh]))
      simp [setUnion, hS0] at hSH; exact hSH
    have hYold_H : SubB Yold H := fun u hu => by
      have hSH := hYold_SH u hu
      have hS0 : S u = false := by
        cases hh : S u; rfl
        exact False.elim (hno1 wnew u.castSucc hXw hu (by simp [Gstar, wnew, Fin.val_last, Fin.val_castSucc, u.isLt, hh]))
      simp [setUnion, hS0] at hSH; exact hSH
    have hXs := hsum_split X1 hX1p; have hYs := hsum_split Y1 hY1p
    change sumW wstar X1 = sumW w Xold + (if X1 wnew then b else 0) at hXs
    change sumW wstar Y1 = sumW w Yold + (if Y1 wnew then b else 0) at hYs
    simp [hXw, hYw] at hXs hYs
    have hXold_le : sumW w Xold ≤ sumW w H := sumW_le_of_sub w hXold_H
    have hSH_disj := sumW_union_disj w (A := S) (B := H) (fun u ⟨h1, h2⟩ => by
      simp [H, B, setDiff, h1] at h2)
    have hX1_ge : 3 * M ≤ sumW wstar X1 := by omega
    have hX1_le : sumW wstar X1 ≤ 9 * M - s := by omega
    have hY1_gt : 2 * a < sumW wstar Y1 + 3 * M := by omega
    -- Xold is independent
    have hXold_ind : IsIndep G Xold := fun u1 u2 hu1 hu2 h12 => by
      have hcm := common_miss_lt h htf_bd h12
      have hsub : SubB (setUnion P Yold) (setCompl (setUnion (nbrB G u1) (nbrB G u2))) := fun y hy => by
        simp only [setUnion, setCompl, nbrB, Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, adjB_false_iff] at hy ⊢
        rcases hy with hyP | hyY
        · exact ⟨fun h1 => hH_no_P u1 y (hXold_H u1 hu1) hyP h1, fun h2 => hH_no_P u2 y (hXold_H u2 hu2) hyP h2⟩
        · exact ⟨fun h1 => hno_old u1 y hu1 hyY h1, fun h2 => hno_old u2 y hu2 hyY h2⟩
      have hd := sumW_union_disj w (A := P) (B := Yold) (fun y ⟨h1, h2⟩ => hdisj_HP y ⟨hYold_H y h2, h1⟩)
      have hle := sumW_le_of_sub w hsub
      omega
    -- Q ∪ P ∪ Xold is triangle-free of weight >= 6*M, contradiction!
    have hT_tf : TriangleFreeOn G (fun u => setUnion (setUnion Q P) Xold u = true) := by
      intro u1 u2 u3 h1 h2 h3 h12 h13 h23
      simp only [setUnion, Bool.or_eq_true] at h1 h2 h3
      rcases h1 with (h1Q | h1P) | h1X <;> rcases h2 with (h2Q | h2P) | h2X <;> rcases h3 with (h3Q | h3P) | h3X
      · exact hQind u1 u2 h1Q h2Q h12
      · exact hQind u1 u2 h1Q h2Q h12
      · exact hQind u1 u2 h1Q h2Q h12
      · exact hQind u1 u3 h1Q h3Q h13
      · exact hno_red_P u2 u3 h2P (by simp [P] at h3P; exact h3P.1) ⟨h23, u1, h1Q, h12, h13⟩
      · exact hH_no_P u3 u2 (hXold_H u3 h3X) h2P (hs.2 _ _ h23)
      · exact hQind u1 u3 h1Q h3Q h13
      · exact hH_no_P u2 u3 (hXold_H u2 h2X) h3P h23
      · exact hXold_ind u2 u3 h2X h3X h23
      · exact hQind u2 u3 h2Q h3Q h23
      · exact hno_red_P u1 u3 h1P (by simp [P] at h3P; exact h3P.1) ⟨h13, u2, h2Q, hs.2 _ _ h12, h23⟩
      · exact hH_no_P u3 u1 (hXold_H u3 h3X) h1P (hs.2 _ _ h13)
      · exact hno_red_P u1 u2 h1P (by simp [P] at h2P; exact h2P.1) ⟨h12, u3, h3Q, hs.2 _ _ h13, hs.2 _ _ h23⟩
      · exact hP_tf u1 u2 u3 h1P h2P h3P h12 h13 h23
      · exact hH_no_P u3 u1 (hXold_H u3 h3X) h1P (hs.2 _ _ h13)
      · exact hH_no_P u2 u1 (hXold_H u2 h2X) h1P (hs.2 _ _ h12)
      · exact hH_no_P u2 u1 (hXold_H u2 h2X) h1P (hs.2 _ _ h12)
      · exact hXold_ind u2 u3 h2X h3X h23
      · exact hQind u2 u3 h2Q h3Q h23
      · exact hH_no_P u1 u3 (hXold_H u1 h1X) h3P h13
      · exact hXold_ind u1 u3 h1X h3X h13
      · exact hH_no_P u1 u2 (hXold_H u1 h1X) h2P h12
      · exact hH_no_P u1 u2 (hXold_H u1 h1X) h2P h12
      · exact hXold_ind u1 u3 h1X h3X h13
      · exact hXold_ind u1 u2 h1X h2X h12
      · exact hXold_ind u1 u2 h1X h2X h12
      · exact hXold_ind u1 u2 h1X h2X h12
    have hT_wt : sumW w (setUnion (setUnion Q P) Xold) = a + sumW w P + sumW w Xold :=
      sumW_union3_disj w
        (fun u ⟨h1, h2⟩ => by simp [P, B, O, setDiff, setCompl, h1] at h2)
        (fun u ⟨h1, h2⟩ => by have := hXold_H u h2; simp [H, B, O, setDiff, setCompl, h1] at this)
        (fun u ⟨h1, h2⟩ => hdisj_HP u ⟨hXold_H u h2, h1⟩)
    have hT_lt := htf_bd (setUnion (setUnion Q P) Xold) hT_tf
    omega

end Rank4Helpers

/-- Main weighted theorem (Brandt 2001, `k = 5`): every finite simple `K_5`-free
    graph with nonnegative `Nat` vertex weights of positive total weight admits
    nonempty sets `X, Y` with no edge between them and `3 * |X| + |Y| >= |V(G)|`. -/
theorem brandt_k5_weighted {n : Nat} (G : Rel n) (hs : Simple G) (hk5 : K5Free G)
    (w : Fin n → Nat) (hw : 0 < totalW w) : M3Ge G w := by
  apply Classical.byContradiction; intro hnot
  have hstrict : ∀ X Y : BSet n, Eligible G w X Y → 3 * sumW w X + sumW w Y < totalW w :=
    fun X Y hE => by
      by_cases hge : 3 * sumW w X + sumW w Y ≥ totalW w
      · exact False.elim (hnot ⟨X, Y, hE, hge⟩)
      · omega
  let posList : List (Fin n) := (List.finRange n).filter (fun v => decide (0 < w v))
  let m := posList.length
  let Gpos : Rel m := fun i j => G (posList.get i) (posList.get j)
  let w0 : Fin m → Nat := fun i => w (posList.get i)
  let wpos : Fin m → Nat := fun i => 12 * w0 i
  have hnd : posList.Nodup := List.Pairwise.filter _ (List.nodup_finRange n)
  have hget_inj : ∀ i j : Fin m, posList.get i = posList.get j → i = j := by
    intro i j heq
    have haux : ∀ (l : List (Fin n)), l.Nodup → ∀ (a b : Fin l.length), l.get a = l.get b → a = b := by
      intro l; induction l with
      | nil => intro _ a; exact Fin.elim0 a
      | cons x r ih =>
        intro hnd_l a b hab
        obtain ⟨hxnot, hndr⟩ := List.nodup_cons.mp hnd_l
        match a, b with
        | ⟨0, _⟩, ⟨0, _⟩ => rfl
        | ⟨0, _⟩, ⟨k + 1, hk⟩ =>
          exfalso; apply hxnot
          have : r.get ⟨k, Nat.lt_of_succ_lt_succ hk⟩ = x := by simpa using hab.symm
          exact this ▸ List.get_mem r _
        | ⟨k + 1, hk⟩, ⟨0, _⟩ =>
          exfalso; apply hxnot
          have : r.get ⟨k, Nat.lt_of_succ_lt_succ hk⟩ = x := by simpa using hab
          exact this ▸ List.get_mem r _
        | ⟨k1 + 1, h1⟩, ⟨k2 + 1, h2⟩ =>
          have := ih hndr ⟨k1, Nat.lt_of_succ_lt_succ h1⟩ ⟨k2, Nat.lt_of_succ_lt_succ h2⟩ (by simpa using hab)
          exact Fin.ext (congrArg (·.val + 1) this)
    exact haux posList hnd i j heq
  have hGpos_s : Simple Gpos := ⟨fun i h => hs.1 _ h, fun i j h => hs.2 _ _ h⟩
  have hGpos_k5 : K5Free Gpos := fun a b c d e h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    hk5 _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hw0_pos : ∀ i : Fin m, 0 < w0 i := fun i => by
    have hm : posList.get i ∈ posList := List.get_mem _ _
    simp only [posList, List.mem_filter, decide_eq_true_eq] at hm
    exact hm.2
  have htot_eq : totalW w0 = totalW w := by
    have hmap_sum : ∀ (xs : List (Fin n)), (xs.map w).sum =
        ((xs.filter (fun v => decide (0 < w v))).map w).sum := by
      intro xs; induction xs with
      | nil => simp
      | cons a r ih =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        by_cases ha : 0 < w a
        · simp [ha, ih]
        · have : w a = 0 := by omega
          simp [this, ih]
    have hget_map : ((List.finRange m).map w0).sum = (posList.map w).sum := by
      have h1 : (List.finRange m).map (fun i => posList.get i) = posList := by
        apply List.ext_getElem
        · simp [m]
        · intro i hi1 hi2; simp [List.getElem_map, List.getElem_finRange]
      have h2 := congrArg (fun l => (l.map w).sum) h1
      rw [List.map_map] at h2
      exact h2
    unfold totalW; rw [hget_map]; exact (hmap_sum (List.finRange n)).symm
  obtain ⟨Gmax, hGs, hGk5, hGsub, hGmax⟩ := exists_max_k5_ext Gpos hGpos_s hGpos_k5
  have hHyp : Hyp Gmax wpos (totalW w) := by
    refine ⟨hGs, hGk5, hw, ?_, fun i => by change 0 < 12 * w0 i; have := hw0_pos i; omega, ?_⟩
    · rw [totalW_scale, htot_eq]
    · intro Xp Yp ⟨_, _, hXne, hYne, hno⟩
      let lift (Zp : BSet m) : BSet n := fun u =>
        (List.finRange m).any (fun i => Zp i && decide (posList.get i = u))
      have hmem_lift : ∀ Zp u, lift Zp u = true ↔ ∃ i : Fin m, Zp i = true ∧ posList.get i = u := by
        intro Zp u; simp only [lift, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨i, _, h1, h2⟩; exact ⟨i, h1, h2⟩
        · rintro ⟨i, h1, h2⟩; exact ⟨i, List.mem_finRange i, h1, h2⟩
      have hsum_lift : ∀ Zp : BSet m, sumW w (lift Zp) = sumW w0 Zp := fun Zp => by
        have hsum_zero : ∀ {α : Type} (xs : List α), (xs.map (fun _ => (0 : Nat))).sum = 0 := by
          intro α xs; induction xs with | nil => rfl | cons _ _ ih => simp [ih]
        have hsum_add_l : ∀ {α : Type} (xs : List α) (f g : α → Nat),
            (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
          intro α xs f g; induction xs with | nil => simp | cons _ _ ih => simp [ih]; omega
        have hstep : ∀ (l : List (Fin m)), l.Nodup →
            ((List.finRange n).map (fun u => if l.any (fun i => Zp i && decide (posList.get i = u)) then w u else 0)).sum =
            (l.map (fun i => if Zp i then w (posList.get i) else 0)).sum := by
          intro l; induction l with
          | nil => intro _; simp [hsum_zero]
          | cons a r ih =>
            intro hnd_l
            obtain ⟨hanot, hndr⟩ := List.nodup_cons.mp hnd_l
            have hih := ih hndr
            cases hZa : Zp a
            · have heq_l : ((List.finRange n).map (fun u => if (a :: r).any (fun i => Zp i && decide (posList.get i = u)) then w u else 0)) =
                  ((List.finRange n).map (fun u => if r.any (fun i => Zp i && decide (posList.get i = u)) then w u else 0)) :=
                List.map_congr_left (fun u _ => by simp [List.any_cons, hZa])
              rw [heq_l, hih]; simp [List.map_cons, List.sum_cons, hZa]
            · have hdisj_pt : ∀ u : Fin n,
                  (if (a :: r).any (fun i => Zp i && decide (posList.get i = u)) then w u else 0) =
                  (if u = posList.get a then w u else 0) +
                  (if r.any (fun i => Zp i && decide (posList.get i = u)) then w u else 0) := fun u => by
                by_cases hu : u = posList.get a
                · subst hu
                  have hr_f : r.any (fun i => Zp i && decide (posList.get i = posList.get a)) = false := by
                    cases hh : r.any (fun i => Zp i && decide (posList.get i = posList.get a))
                    · rfl
                    · simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hh
                      obtain ⟨i, hir, _, heq⟩ := hh
                      exact False.elim (hanot (hget_inj i a heq ▸ hir))
                  simp only [List.any_cons, hZa, Bool.true_and, decide_true, Bool.true_or, ↓reduceIte, hr_f, Bool.false_eq_true, Nat.add_zero]
                · have hneq : decide (posList.get a = u) = false := decide_eq_false (fun h => hu h.symm)
                  simp only [List.any_cons, hZa, Bool.true_and, hneq, Bool.false_or, hu, ↓reduceIte, Nat.zero_add]
              have hsum_add : ((List.finRange n).map (fun u => if (a :: r).any (fun i => Zp i && decide (posList.get i = u)) then w u else 0)).sum =
                  ((List.finRange n).map (fun u => if u = posList.get a then w u else 0)).sum +
                  ((List.finRange n).map (fun u => if r.any (fun i => Zp i && decide (posList.get i = u)) then w u else 0)).sum := by
                have hc := congrArg List.sum (List.map_congr_left (l := List.finRange n) (fun u _ => hdisj_pt u))
                rw [hc, hsum_add_l]
              have hsingle : ((List.finRange n).map (fun u => if u = posList.get a then w u else 0)).sum = w (posList.get a) := by
                simpa [sumW, singletonB] using sumW_singleton w (posList.get a)
              rw [hsum_add, hsingle, hih]
              simp [List.map_cons, List.sum_cons, hZa]
        exact hstep (List.finRange m) (List.nodup_finRange m)
      have hE : Eligible G w (lift Xp) (lift Yp) :=
        ⟨fun u hu => by obtain ⟨i, _, rfl⟩ := (hmem_lift Xp u).mp hu; exact hw0_pos i,
         fun u hu => by obtain ⟨i, _, rfl⟩ := (hmem_lift Yp u).mp hu; exact hw0_pos i,
         let ⟨i, hi⟩ := hXne; ⟨posList.get i, (hmem_lift Xp _).mpr ⟨i, hi, rfl⟩⟩,
         let ⟨i, hi⟩ := hYne; ⟨posList.get i, (hmem_lift Yp _).mpr ⟨i, hi, rfl⟩⟩,
         fun u v hu hv huv => by
           obtain ⟨i, hi, rfl⟩ := (hmem_lift Xp u).mp hu
           obtain ⟨j, hj, rfl⟩ := (hmem_lift Yp v).mp hv
           exact hno i j hi hj (hGsub i j huv)⟩
      have hlt := hstrict (lift Xp) (lift Yp) hE
      rw [hsum_lift Xp, hsum_lift Yp] at hlt
      have hsum_mul12 : ∀ (xs : List (Fin m)) (f : Fin m → Nat),
          (xs.map (fun i => 12 * f i)).sum = 12 * (xs.map f).sum := by
        intro xs f; induction xs with | nil => simp | cons _ _ ih => simp [ih, Nat.mul_add]
      have hsX : sumW wpos Xp = 12 * sumW w0 Xp := by
        unfold sumW wpos; rw [← hsum_mul12]
        congr 1; apply List.map_congr_left; intro i _; cases Xp i <;> simp
      have hsY : sumW wpos Yp = 12 * sumW w0 Yp := by
        unfold sumW wpos; rw [← hsum_mul12]
        congr 1; apply List.map_congr_left; intro i _; cases Yp i <;> simp
      omega
  exact no_max_hyp hHyp hGmax

/-- Unweighted `M_3` formulation of Brandt's conjecture at `k = 5`. -/
theorem brandt_k5_M3 {n : Nat} (G : Rel n) (hs : Simple G) (hk5 : CliqueFree G 5) (hn : 0 < n) :
    M3Ge G (fun _ => 1) :=
  brandt_k5_weighted G hs ((K5Free_iff_CliqueFree5 hs).mpr hk5) (fun _ => 1) (totalW_pos_of_pos hn)

/-- Brandt's conjecture at `k = 5` (Woodall's binding number form): every finite
    nonempty simple `K_5`-free graph satisfies `bind(G) <= 3`. -/
theorem brandt_k5 {n : Nat} (G : Rel n) (hs : Simple G) (hk5 : CliqueFree G 5) (hn : 0 < n) :
    BindLeThree G :=
  bindLeThree_of_M3Ge (brandt_k5_M3 G hs hk5 hn)

end BrandtK5
