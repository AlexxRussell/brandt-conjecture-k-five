module
public import BrandtK5.RW
public import BrandtK5.Sun

/-! Complete proof of the Weighted Rank-3 Theorem (Appendix A.5-A.6 of the
    master proof): for every simple graph `G : Rel n` and nonnegative `Nat`
    weights `w : Fin n -> Nat` with `0 < totalW w` that is `K4`-free on the
    positive-weight support, there exist eligible `X, Y` with
    `9 * sumW w X + 3 * sumW w Y >= 4 * totalW w`. Pure `Init`. -/
@[expose] public section
namespace BrandtK5

section Rank3Section

private theorem lcongR {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x = g x) : (xs.map f).sum = (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons a r ih =>
    simp only [List.map_cons, List.sum_cons, h a List.mem_cons_self,
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem lmulR {α : Type} (xs : List α) (c : Nat) (f : α → Nat) :
    (xs.map (fun x => c * f x)).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a r ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

private theorem laddR {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a r ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem list_sum_leR {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    simp only [List.map_cons, List.sum_cons]
    have := h a List.mem_cons_self
    have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx)); omega

/-- Clean list-based closed walk predicate (avoids dependent proof inside type). -/
def ClosedWalk {n : Nat} (J : Rel n) (S : BSet n) (cyc : List (Fin n)) : Prop :=
  ∃ hne : 0 < cyc.length, (∀ v ∈ cyc, S v = true) ∧
    (∀ i : Fin cyc.length, J (cyc.get i) (cyc.get ⟨(i.val + 1) % cyc.length, Nat.mod_lt _ hne⟩))

/-- Path in `J` from `u` to `v` supported on `S` of edge length `len`. -/
inductive WalkOn {n : Nat} (J : Rel n) (S : BSet n) : Fin n → Fin n → Nat → Prop
  | refl (u : Fin n) (hu : S u = true) : WalkOn J S u u 0
  | step {u v w : Fin n} {m : Nat} : S u = true → J u v → WalkOn J S v w m → WalkOn J S u w (m + 1)

theorem walkOn_trans {n : Nat} {J : Rel n} {S : BSet n} {u v w : Fin n} {m1 m2 : Nat}
    (h1 : WalkOn J S u v m1) (h2 : WalkOn J S v w m2) : WalkOn J S u w (m1 + m2) := by
  induction h1 with
  | refl _ _ => simpa using h2
  | @step u' v' _ k hu huv _ ih =>
    have := ih h2
    rw [show (k + 1) + m2 = (k + m2) + 1 by omega]
    exact .step hu huv this

theorem walkOn_symm {n : Nat} {J : Rel n} {S : BSet n} (hs : Simple J) {u v : Fin n} {m : Nat}
    (h : WalkOn J S u v m) : WalkOn J S v u m := by
  induction h with
  | refl u hu => exact .refl u hu
  | @step u' v' _ _ hu huv hvw ih =>
    have hv : S v' = true := by
      cases hvw with | refl _ hv => exact hv | step hv _ _ => exact hv
    exact walkOn_trans ih (.step hv (hs.2 _ _ huv) (.refl u' hu))

theorem walkOn_to_list {n : Nat} {J : Rel n} {S : BSet n} {u v : Fin n} {m : Nat}
    (h : WalkOn J S u v m) :
    ∃ p : List (Fin n), p.length = m + 1 ∧ p.head? = some u ∧ p.getLast? = some v ∧
      (∀ x ∈ p, S x = true) ∧
      (∀ (i : Nat) (hi : i + 1 < p.length), J (p.get ⟨i, by omega⟩) (p.get ⟨i + 1, hi⟩)) := by
  induction h with
  | refl u hu =>
    exact ⟨[u], rfl, rfl, rfl, fun x hx => by simp at hx; rwa [hx], fun _ hi => by simp at hi⟩
  | step hu huv _ ih =>
    obtain ⟨p, hlen, hhd, hlast, hS, hstep⟩ := ih
    refine ⟨_ :: p, by simp [hlen], rfl, ?_, fun x hx => ?_, fun i hi => ?_⟩
    · cases p with
      | nil => simp at hlen
      | cons a r => simpa [List.getLast?_cons_cons] using hlast
    · rcases List.mem_cons.mp hx with rfl | hr
      · exact hu
      · exact hS x hr
    · cases i with
      | zero =>
        cases p with
        | nil => simp at hlen
        | cons a r =>
          simp only [List.head?_cons, Option.some.injEq] at hhd
          change J _ a; rw [hhd]; exact huv
      | succ j =>
        exact hstep j (by simp at hi; omega)

/-- If a simple graph on `S` is not bipartite, it contains an odd closed walk. -/
theorem exists_odd_closed_walk {n : Nat} (J : Rel n) (hs : Simple J) (S : BSet n)
    (hnonbip : ¬ ∃ A : BSet n,
      (∀ u v, S u = true → S v = true → A u = true → A v = true → ¬ J u v) ∧
      (∀ u v, S u = true → S v = true → A u = false → A v = false → ¬ J u v)) :
    ∃ cyc : List (Fin n), ClosedWalk J S cyc ∧ cyc.length % 2 = 1 := by
  let Reach (u v : Fin n) : Prop := ∃ m, WalkOn J S u v m
  have hReach_symm : ∀ u v, Reach u v → Reach v u := fun u v ⟨m, hm⟩ => ⟨m, walkOn_symm hs hm⟩
  have hReach_trans : ∀ u v w, Reach u v → Reach v w → Reach u w :=
    fun u v w ⟨m1, h1⟩ ⟨m2, h2⟩ => ⟨m1 + m2, walkOn_trans h1 h2⟩
  by_cases hsame : ∃ u v : Fin n, S u = true ∧ S v = true ∧ J u v ∧
      ∃ m1 m2, m1 % 2 = m2 % 2 ∧ (∃ r, WalkOn J S r u m1 ∧ WalkOn J S r v m2)
  · obtain ⟨u, v, hu, hv, huv, m1, m2, hpar, r, hru, hrv⟩ := hsame
    have hloop : WalkOn J S u u (m1 + (m2 + 1)) :=
      walkOn_trans (walkOn_symm hs hru) (walkOn_trans hrv (.step hv (hs.2 _ _ huv) (.refl u hu)))
    obtain ⟨p, hlen, hhd, hlast, hSp, hstep⟩ := walkOn_to_list hloop
    let cyc := p.dropLast
    have hcy_len : cyc.length = m1 + m2 + 1 := by
      simp [cyc, List.length_dropLast, hlen]; omega
    have hcy_pos : 0 < cyc.length := by omega
    have hne_p : p ≠ [] := fun he => by rw [he] at hlen; simp at hlen
    have hp_get_last : p.get ⟨m1 + m2 + 1, by omega⟩ = u := by
      have : p.getLast hne_p = u := by
        have := List.getLast?_eq_some_getLast hne_p
        rw [this] at hlast; exact Option.some.inj hlast
      simpa [List.getLast_eq_getElem, hlen, Nat.add_assoc] using this
    have hp_get_0 : p.get ⟨0, by omega⟩ = u := by
      cases p with
      | nil => simp at hlen
      | cons a rest => simpa using hhd
    have hmem_dl : ∀ {α : Type} (xs : List α) {x : α}, x ∈ xs.dropLast → x ∈ xs := by
      intro α xs; induction xs with
      | nil => simp
      | cons a r ih =>
        cases r with
        | nil => simp
        | cons b r' =>
          intro x hx; rcases List.mem_cons.mp hx with rfl | hr
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih hr)
    refine ⟨cyc, ⟨hcy_pos, fun x hx => hSp x (hmem_dl p hx), fun i => ?_⟩, by omega⟩
    have hget_cyc : ∀ j (hj : j < cyc.length), cyc.get ⟨j, hj⟩ = p.get ⟨j, by omega⟩ := fun j hj => by
      simp [cyc, List.get_eq_getElem, List.getElem_dropLast]
    by_cases hlast_i : i.val + 1 < cyc.length
    · have hm : (i.val + 1) % cyc.length = i.val + 1 := Nat.mod_eq_of_lt hlast_i
      rw [hget_cyc i.val i.isLt, hget_cyc ((i.val + 1) % cyc.length) (Nat.mod_lt _ hcy_pos)]
      simpa [hm] using hstep i.val (by omega)
    · have he : i.val + 1 = cyc.length := by omega
      have hm : (i.val + 1) % cyc.length = 0 := by rw [he, Nat.mod_self]
      rw [hget_cyc i.val i.isLt, hget_cyc ((i.val + 1) % cyc.length) (Nat.mod_lt _ hcy_pos)]
      have h0 : p.get ⟨(i.val + 1) % cyc.length, by omega⟩ = p.get ⟨i.val + 1, by omega⟩ := by
        rw [show (⟨(i.val + 1) % cyc.length, by omega⟩ : Fin p.length) = ⟨0, by omega⟩ from Fin.ext hm,
          show (⟨i.val + 1, by omega⟩ : Fin p.length) = ⟨m1 + m2 + 1, by omega⟩ from Fin.ext (by dsimp only; omega)]
        exact hp_get_0.trans hp_get_last.symm
      rw [h0]; exact hstep i.val (by omega)
  · -- Otherwise parity relative to any component representative gives a bipartition!
    exfalso; refine hnonbip ?_
    let rep (u : Fin n) : Fin n := by
      classical exact if h : ∃ r : Fin n, S r = true ∧ Reach r u then
        ((List.finRange n).find? (fun r => decide (S r = true ∧ Reach r u))).getD u
      else u
    have hrep_spec : ∀ u, S u = true → S (rep u) = true ∧ Reach (rep u) u ∧
        (∀ v, S v = true → Reach u v → rep u = rep v) := fun u hu => by
      classical
      have hex : ∃ r : Fin n, S r = true ∧ Reach r u := ⟨u, hu, 0, .refl u hu⟩
      have hfind : ∃ r0, (List.finRange n).find? (fun r => decide (S r = true ∧ Reach r u)) = some r0 := by
        have hsome := List.find?_isSome (p := fun r => decide (S r = true ∧ Reach r u)) (xs := List.finRange n)
        have h1 : ((List.finRange n).find? (fun r => decide (S r = true ∧ Reach r u))).isSome = true :=
          hsome.mpr ⟨u, List.mem_finRange u, decide_eq_true ⟨hu, 0, .refl u hu⟩⟩
        exact Option.isSome_iff_exists.mp h1
      obtain ⟨r0, hr0⟩ := hfind
      have hr0_p : S r0 = true ∧ Reach r0 u :=
        of_decide_eq_true (List.find?_some (p := fun r => decide (S r = true ∧ Reach r u)) hr0)
      have hreq : rep u = r0 := by
        change (if h : ∃ r : Fin n, S r = true ∧ Reach r u then
          ((List.finRange n).find? (fun r => decide (S r = true ∧ Reach r u))).getD u else u) = r0
        rw [dite_eq_left hex, hr0]; rfl
      refine ⟨hreq ▸ hr0_p.1, hreq ▸ hr0_p.2, fun v hSv huv => ?_⟩
      have hexv : ∃ r : Fin n, S r = true ∧ Reach r v := ⟨u, hu, huv⟩
      have hpeq : (fun r : Fin n => decide (S r = true ∧ Reach r u)) =
          (fun r : Fin n => decide (S r = true ∧ Reach r v)) := by
        funext r
        have hiff : (S r = true ∧ Reach r u) ↔ (S r = true ∧ Reach r v) :=
          ⟨fun ⟨hsr, hr⟩ => ⟨hsr, hReach_trans r u v hr huv⟩,
           fun ⟨hsr, hr⟩ => ⟨hsr, hReach_trans r v u hr (hReach_symm u v huv)⟩⟩
        by_cases hp : S r = true ∧ Reach r u
        · rw [decide_eq_true hp, decide_eq_true (hiff.mp hp)]
        · rw [decide_eq_false hp, decide_eq_false (mt hiff.mpr hp)]
      change (if h : ∃ r : Fin n, S r = true ∧ Reach r u then
          ((List.finRange n).find? (fun r => decide (S r = true ∧ Reach r u))).getD u else u) =
        (if h : ∃ r : Fin n, S r = true ∧ Reach r v then
          ((List.finRange n).find? (fun r => decide (S r = true ∧ Reach r v))).getD v else v)
      rw [dite_eq_left hex, dite_eq_left hexv, ← hpeq, hr0]; rfl
    let A : BSet n := fun u => by
      classical exact decide (S u = true ∧ ∃ m, WalkOn J S (rep u) u m ∧ m % 2 = 0)
    refine ⟨A, fun u v hu hv hAu hAv huv => ?_, fun u v hu hv hAu hAv huv => ?_⟩
    · classical simp only [A, decide_eq_true_eq] at hAu hAv
      obtain ⟨_, m1, h1, hp1⟩ := hAu
      obtain ⟨_, m2, h2, hp2⟩ := hAv
      have hr := (hrep_spec u hu).2.2 v hv ⟨1, .step hu huv (.refl v hv)⟩
      exact hsame ⟨u, v, hu, hv, huv, m1, m2, hp1.trans hp2.symm, rep u, h1, hr ▸ h2⟩
    · classical simp only [A, decide_eq_false_iff_not] at hAu hAv
      have hr := (hrep_spec u hu).2.2 v hv ⟨1, .step hu huv (.refl v hv)⟩
      obtain ⟨m1, h1⟩ := (hrep_spec u hu).2.1
      obtain ⟨m2, h2⟩ := (hrep_spec v hv).2.1
      have hp1 : m1 % 2 = 1 := by
        by_cases e : m1 % 2 = 0; exact False.elim (hAu ⟨hu, m1, h1, e⟩); omega
      have hp2 : m2 % 2 = 1 := by
        by_cases e : m2 % 2 = 0; exact False.elim (hAv ⟨hv, m2, h2, e⟩); omega
      exact hsame ⟨u, v, hu, hv, huv, m1, m2, hp1.trans hp2.symm, rep u, h1, hr ▸ h2⟩

/-- Shortest odd closed walk in a simple triangle-free graph with min degree `> |S|/3`
    has length 5 (Section A.6 of the master proof). -/
theorem exists_five_cycle_of_nonbip {n : Nat} (J : Rel n) (hs : Simple J) (htf : TriangleFree J)
    (w : Fin n → Nat)
    (_hJS : ∀ u v, J u v → 0 < w u ∧ 0 < w v)
    (hdeg : ∀ v, 0 < w v → totalW w < 3 * wdeg J w v)
    (hnonbip : ¬ ∃ A : BSet n,
      (∀ u v, 0 < w u → 0 < w v → A u = true → A v = true → ¬ J u v) ∧
      (∀ u v, 0 < w u → 0 < w v → A u = false → A v = false → ¬ J u v)) :
    ∃ c0 c1 c2 c3 c4 : Fin n,
      0 < w c0 ∧ 0 < w c1 ∧ 0 < w c2 ∧ 0 < w c3 ∧ 0 < w c4 ∧
      J c0 c1 ∧ J c1 c2 ∧ J c2 c3 ∧ J c3 c4 ∧ J c4 c0 := by
  let S : BSet n := fun v => decide (0 < w v)
  have hnbS : ¬ ∃ A : BSet n,
      (∀ u v, S u = true → S v = true → A u = true → A v = true → ¬ J u v) ∧
      (∀ u v, S u = true → S v = true → A u = false → A v = false → ¬ J u v) :=
    fun ⟨A, h1, h2⟩ => hnonbip ⟨A, fun u v hu hv => h1 u v (decide_eq_true hu) (decide_eq_true hv),
      fun u v hu hv => h2 u v (decide_eq_true hu) (decide_eq_true hv)⟩
  obtain ⟨cyc0, hcw0, hodd0⟩ := exists_odd_closed_walk J hs S hnbS
  let P (k : Nat) : Prop := k % 2 = 1 ∧ ∃ cyc : List (Fin n), cyc.length = k ∧ ClosedWalk J S cyc
  obtain ⟨k, ⟨hkodd, cyc, hklen, ⟨hpos, hScyc, hstep⟩⟩, hmin⟩ := exists_min_nat P ⟨cyc0.length, hodd0, cyc0, rfl, hcw0⟩
  have hmin_ge5 : 5 ≤ k := by
    by_cases h1 : k = 1
    · have hcl : cyc.length = 1 := hklen.trans h1
      have e := hstep ⟨0, by rw [hcl]; decide⟩
      have hm : (0 + 1) % cyc.length = 0 := by rw [hcl]
      have hidx : (⟨(0 + 1) % cyc.length, Nat.mod_lt _ hpos⟩ : Fin cyc.length) = ⟨0, by rw [hcl]; decide⟩ := Fin.ext hm
      rw [hidx] at e; exact False.elim (hs.1 _ e)
    · by_cases h3 : k = 3
      · have hcl : cyc.length = 3 := hklen.trans h3
        have e0 := hstep ⟨0, by rw [hcl]; decide⟩
        have e1 := hstep ⟨1, by rw [hcl]; decide⟩
        have e2 := hstep ⟨2, by rw [hcl]; decide⟩
        have h0' : (⟨(0 + 1) % cyc.length, Nat.mod_lt _ hpos⟩ : Fin cyc.length) = ⟨1, by rw [hcl]; decide⟩ := Fin.ext (by dsimp only; rw [hcl])
        have h1' : (⟨(1 + 1) % cyc.length, Nat.mod_lt _ hpos⟩ : Fin cyc.length) = ⟨2, by rw [hcl]; decide⟩ := Fin.ext (by dsimp only; rw [hcl])
        have h2' : (⟨(2 + 1) % cyc.length, Nat.mod_lt _ hpos⟩ : Fin cyc.length) = ⟨0, by rw [hcl]; decide⟩ := Fin.ext (by dsimp only; rw [hcl])
        rw [h0'] at e0; rw [h1'] at e1; rw [h2'] at e2
        exact False.elim (htf _ _ _ e0 (hs.2 _ _ e2) e1)
      · omega
  -- Helper: given an arc from i to j of length g (forward mod k), build a closed walk of length g + 2 through v
  have harc_walk : ∀ (v : Fin n), S v = true → ∀ (i j : Fin cyc.length),
      J v (cyc.get i) → J v (cyc.get j) →
      let g := (j.val + cyc.length - i.val) % cyc.length
      g % 2 = 1 → k ≤ g + 2 := by
    intro v hv i j hvi hvj g hgodd
    let arc : List (Fin n) := v :: (List.range (g + 1)).map (fun t => cyc.get ⟨(i.val + t) % cyc.length, Nat.mod_lt _ hpos⟩)
    have hlen_arc : arc.length = g + 2 := by simp [arc]
    have hpos_arc : 0 < arc.length := by omega
    have hcw_arc : ClosedWalk J S arc := by
      refine ⟨hpos_arc, fun x hx => ?_, fun idx => ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hr
        · exact hv
        · obtain ⟨t, _, rfl⟩ := List.mem_map.mp hr
          exact hScyc _ (List.get_mem _ _)
      · by_cases h0 : idx.val = 0
        · have h1 : arc.get idx = v := by simp [arc, h0, List.get_eq_getElem]
          have h2 : arc.get ⟨(idx.val + 1) % arc.length, Nat.mod_lt _ hpos_arc⟩ = cyc.get i := by
            have hm : (idx.val + 1) % arc.length = 1 := by rw [h0]; exact Nat.mod_eq_of_lt (by omega)
            have hidx_eq : (⟨(idx.val + 1) % arc.length, Nat.mod_lt _ hpos_arc⟩ : Fin arc.length) = ⟨1, by omega⟩ := Fin.ext hm
            rw [hidx_eq]; simp [arc, List.get_eq_getElem, Nat.mod_eq_of_lt i.isLt]
          rw [h1, h2]; exact hvi
        · by_cases hlast : idx.val + 1 = arc.length
          · have h1 : arc.get idx = cyc.get j := by
              have hmod : (i.val + g) % cyc.length = j.val := by
                have hi := i.isLt; have hj := j.isLt
                dsimp [g]
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                  show i.val + (j.val + cyc.length - i.val) = j.val + cyc.length by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt hj]
              have : arc.get idx = cyc.get ⟨(i.val + g) % cyc.length, Nat.mod_lt _ hpos⟩ := by
                obtain ⟨iv, hiv⟩ := idx
                cases iv with
                | zero => exact False.elim (h0 rfl)
                | succ m =>
                  have hm : m = g := by dsimp at hlast; omega
                  simp [arc, List.get_eq_getElem, hm]
              rw [this]; congr 1; exact Fin.ext hmod
            have h2 : arc.get ⟨(idx.val + 1) % arc.length, Nat.mod_lt _ hpos_arc⟩ = v := by
              have hm : (idx.val + 1) % arc.length = 0 := by rw [hlast, Nat.mod_self]
              have hidx_eq : (⟨(idx.val + 1) % arc.length, Nat.mod_lt _ hpos_arc⟩ : Fin arc.length) = ⟨0, hpos_arc⟩ := Fin.ext hm
              rw [hidx_eq]; simp [arc, List.get_eq_getElem]
            rw [h1, h2]; exact hs.2 _ _ hvj
          · obtain ⟨iv, hiv⟩ := idx
            cases iv with
            | zero => exact False.elim (h0 rfl)
            | succ m =>
              have hm1 : (m + 1 + 1) % arc.length = m + 2 := Nat.mod_eq_of_lt (by dsimp at hlast; omega)
              have h1 : arc.get ⟨m + 1, hiv⟩ = cyc.get ⟨(i.val + m) % cyc.length, Nat.mod_lt _ hpos⟩ := by
                simp [arc, List.get_eq_getElem]
              have h2 : arc.get ⟨(m + 1 + 1) % arc.length, Nat.mod_lt _ hpos_arc⟩ =
                  cyc.get ⟨((i.val + m) % cyc.length + 1) % cyc.length, Nat.mod_lt _ hpos⟩ := by
                have hmod : (i.val + (m + 1)) % cyc.length = ((i.val + m) % cyc.length + 1) % cyc.length := by
                  rw [Nat.add_mod ((i.val + m) % cyc.length), Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
                have hidx_eq : (⟨(m + 1 + 1) % arc.length, Nat.mod_lt _ hpos_arc⟩ : Fin arc.length) = ⟨m + 2, by dsimp at hlast; omega⟩ := Fin.ext hm1
                rw [hidx_eq]; simp [arc, List.get_eq_getElem, hmod]
              rw [h1, h2]; exact hstep ⟨(i.val + m) % cyc.length, Nat.mod_lt _ hpos⟩
    exact hmin (g + 2) ⟨by omega, arc, hlen_arc, hcw_arc⟩
  -- Every v ∈ S sees at most 2 positions of cyc!
  have hseen_le2 : ∀ v : Fin n, 0 < w v → posSeen J cyc v ≤ 2 := by
    intro v hwv
    apply Classical.byContradiction; intro hgt
    have hge3 : 3 ≤ cardB (fun i : Fin cyc.length => adjB J v (cyc.get i)) := by
      unfold posSeen at hgt; omega
    -- Extract 3 distinct indices i1 < i2 < i3 in cyc seen by v
    have hsorted : ∀ (l : List (Fin cyc.length)), l.Pairwise (·.val < ·.val) →
        3 ≤ (l.filter (fun i => adjB J v (cyc.get i))).length →
        ∃ i1 i2 i3 : Fin cyc.length, i1.val < i2.val ∧ i2.val < i3.val ∧
          J v (cyc.get i1) ∧ J v (cyc.get i2) ∧ J v (cyc.get i3) := by
      intro l hp hlen
      have hf := hp.filter (fun i => adjB J v (cyc.get i))
      match hm : l.filter (fun i => adjB J v (cyc.get i)) with
      | [] => rw [hm] at hlen; simp at hlen
      | [_] => rw [hm] at hlen; simp at hlen
      | [_, _] => rw [hm] at hlen; simp at hlen
      | a :: b :: c :: rest =>
        rw [hm] at hf
        have hpw1 := List.pairwise_cons.mp hf
        have hpw2 := List.pairwise_cons.mp hpw1.2
        have hmem : ∀ x ∈ a :: b :: c :: rest, adjB J v (cyc.get x) = true :=
          fun x hx => (List.mem_filter.mp (show x ∈ l.filter (fun i => adjB J v (cyc.get i)) by rw [hm]; exact hx)).2
        exact ⟨a, b, c, hpw1.1 b List.mem_cons_self, hpw2.1 c List.mem_cons_self,
          (adjB_iff J _ _).mp (hmem a List.mem_cons_self),
          (adjB_iff J _ _).mp (hmem b (List.mem_cons_of_mem _ List.mem_cons_self)),
          (adjB_iff J _ _).mp (hmem c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))⟩
    have hpw_fr : (List.finRange cyc.length).Pairwise (·.val < ·.val) :=
      List.pairwise_iff_getElem.mpr (fun i j hi hj hij => by simpa [List.getElem_finRange] using hij)
    have hlen_f : 3 ≤ ((List.finRange cyc.length).filter (fun i => adjB J v (cyc.get i))).length := by
      have aux : ∀ l : List (Fin cyc.length), (l.map (fun i => if adjB J v (cyc.get i) then 1 else 0)).sum =
          (l.filter (fun i => adjB J v (cyc.get i))).length := by
        intro l; induction l with
        | nil => simp
        | cons x r ih =>
          cases h : adjB J v (cyc.get x)
          · simp only [List.map_cons, List.sum_cons, h, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
            rw [List.filter_cons_of_neg (by simpa [List.get_eq_getElem] using h)]; exact ih
          · simp only [List.map_cons, List.sum_cons, h, ↓reduceIte, List.filter_cons_of_pos, List.length_cons]
            rw [ih, Nat.add_comm]
      have hcard : ((List.finRange cyc.length).map (fun i => if adjB J v (cyc.get i) then 1 else 0)).sum =
          cardB (fun i : Fin cyc.length => adjB J v (cyc.get i)) := rfl
      rw [← hcard, aux] at hge3; exact hge3
    obtain ⟨i1, i2, i3, h12, h23, hv1, hv2, hv3⟩ := hsorted (List.finRange cyc.length) hpw_fr hlen_f
    let g1 := i2.val - i1.val
    let g2 := i3.val - i2.val
    let g3 := cyc.length + i1.val - i3.val
    have hg_sum : g1 + g2 + g3 = cyc.length := by omega
    have hg1_ge2 : 2 ≤ g1 := by
      by_cases h1 : g1 = 1
      · have he : (i1.val + 1) % cyc.length = i2.val := by rw [show i1.val + 1 = i2.val by omega, Nat.mod_eq_of_lt i2.isLt]
        have e := hstep i1
        rw [show (⟨(i1.val + 1) % cyc.length, Nat.mod_lt _ hpos⟩ : Fin cyc.length) = i2 from Fin.ext he] at e
        exact False.elim (htf v _ _ hv1 hv2 e)
      · omega
    have hg2_ge2 : 2 ≤ g2 := by
      by_cases h1 : g2 = 1
      · have he : (i2.val + 1) % cyc.length = i3.val := by rw [show i2.val + 1 = i3.val by omega, Nat.mod_eq_of_lt i3.isLt]
        have e := hstep i2
        rw [show (⟨(i2.val + 1) % cyc.length, Nat.mod_lt _ hpos⟩ : Fin cyc.length) = i3 from Fin.ext he] at e
        exact False.elim (htf v _ _ hv2 hv3 e)
      · omega
    have hg3_ge2 : 2 ≤ g3 := by
      by_cases h1 : g3 = 1
      · have he : (i3.val + 1) % cyc.length = i1.val := by
          have hi3 := i3.isLt; have hi1 := i1.isLt
          rw [show i3.val + 1 = i1.val + cyc.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi1]
        have e := hstep i3
        rw [show (⟨(i3.val + 1) % cyc.length, Nat.mod_lt _ hpos⟩ : Fin cyc.length) = i1 from Fin.ext he] at e
        exact False.elim (htf v _ _ hv3 hv1 e)
      · omega
    have hS_v : S v = true := decide_eq_true hwv
    have he1 : (i2.val + cyc.length - i1.val) % cyc.length = g1 := by
      rw [show i2.val + cyc.length - i1.val = g1 + cyc.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have he2 : (i3.val + cyc.length - i2.val) % cyc.length = g2 := by
      rw [show i3.val + cyc.length - i2.val = g2 + cyc.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have he3 : (i1.val + cyc.length - i3.val) % cyc.length = g3 := by
      rw [Nat.add_comm i1.val cyc.length]
      exact Nat.mod_eq_of_lt (by have := i1.isLt; have := i3.isLt; omega)
    have hodd_case : g1 % 2 = 1 ∨ g2 % 2 = 1 ∨ g3 % 2 = 1 := by omega
    rcases hodd_case with h | h | h
    · have hw := harc_walk v hS_v i1 i2 hv1 hv2 (by change ((i2.val + cyc.length - i1.val) % cyc.length) % 2 = 1; rw [he1]; exact h)
      change k ≤ (i2.val + cyc.length - i1.val) % cyc.length + 2 at hw; rw [he1] at hw; omega
    · have hw := harc_walk v hS_v i2 i3 hv2 hv3 (by change ((i3.val + cyc.length - i2.val) % cyc.length) % 2 = 1; rw [he2]; exact h)
      change k ≤ (i3.val + cyc.length - i2.val) % cyc.length + 2 at hw; rw [he2] at hw; omega
    · have hw := harc_walk v hS_v i3 i1 hv3 hv1 (by change ((i1.val + cyc.length - i3.val) % cyc.length) % 2 = 1; rw [he3]; exact h)
      change k ≤ (i1.val + cyc.length - i3.val) % cyc.length + 2 at hw; rw [he3] at hw; omega
  -- Double count: k * W < 3 * sum d_J(cyc_i) = 3 * sum w v * posSeen v <= 6 * W => k < 6 => k = 5!
  have hk_eq5 : k = 5 := by
    have hdc := sum_wdeg_eq_sum_posSeen' J hs w cyc
    have hhi : (cyc.map (fun u => wdeg J w u)).sum ≤ 2 * totalW w := by
      rw [hdc]
      have h1 := sumW_const_bound w (allB n) (posSeen J cyc) 2 (fun v _ hwv => hseen_le2 v hwv)
      rw [sumW_all] at h1
      have heq : ((List.finRange n).map (fun v => if allB n v then w v * posSeen J cyc v else 0)).sum =
          ((List.finRange n).map (fun v => w v * posSeen J cyc v)).sum :=
        congrArg List.sum (List.map_congr_left (fun v _ => by simp [allB]))
      rwa [heq] at h1
    have hlo : k * (totalW w + 1) ≤ 3 * (cyc.map (fun u => wdeg J w u)).sum := by
      rw [← hklen]
      have aux : ∀ xs : List (Fin n), (∀ u ∈ xs, totalW w + 1 ≤ 3 * wdeg J w u) →
          xs.length * (totalW w + 1) ≤ 3 * (xs.map (fun u => wdeg J w u)).sum := by
        intro xs h; induction xs with
        | nil => simp
        | cons a r ih =>
          simp only [List.length_cons, List.map_cons, List.sum_cons]
          rw [Nat.succ_mul r.length (totalW w + 1), Nat.mul_add 3]
          have h1 := h a List.mem_cons_self
          have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
          omega
      exact aux cyc (fun u hu => by have := hdeg u (of_decide_eq_true (hScyc u hu)); omega)
    have hWpos : 0 < totalW w := by
      have h0 := of_decide_eq_true (hScyc (cyc.get ⟨0, hpos⟩) (List.get_mem _ _))
      exact sumW_all w ▸ sumW_pos_of_mem w (A := allB n) rfl h0
    have hlt6 : k * totalW w < 6 * totalW w := by
      have : k * totalW w + k = k * (totalW w + 1) := (Nat.mul_succ k (totalW w)).symm
      omega
    have hk_lt6 : k < 6 := by
      apply Classical.byContradiction; intro hge
      have := Nat.mul_le_mul_right (totalW w) (show 6 ≤ k by omega); omega
    omega
  have hc5 : cyc.length = 5 := hklen.trans hk_eq5
  refine ⟨cyc.get ⟨0, by omega⟩, cyc.get ⟨1, by omega⟩, cyc.get ⟨2, by omega⟩,
          cyc.get ⟨3, by omega⟩, cyc.get ⟨4, by omega⟩,
          of_decide_eq_true (hScyc _ (List.get_mem _ _)),
          of_decide_eq_true (hScyc _ (List.get_mem _ _)),
          of_decide_eq_true (hScyc _ (List.get_mem _ _)),
          of_decide_eq_true (hScyc _ (List.get_mem _ _)),
          of_decide_eq_true (hScyc _ (List.get_mem _ _)), ?_, ?_, ?_, ?_, ?_⟩
  · have e := hstep ⟨0, by omega⟩; rw [show (⟨(0 + 1) % cyc.length, Nat.mod_lt _ hpos⟩ : Fin cyc.length) = ⟨1, by omega⟩ from Fin.ext (by dsimp only; rw [hc5])] at e; exact e
  · have e := hstep ⟨1, by omega⟩; rw [show (⟨(1 + 1) % cyc.length, Nat.mod_lt _ hpos⟩ : Fin cyc.length) = ⟨2, by omega⟩ from Fin.ext (by dsimp only; rw [hc5])] at e; exact e
  · have e := hstep ⟨2, by omega⟩; rw [show (⟨(2 + 1) % cyc.length, Nat.mod_lt _ hpos⟩ : Fin cyc.length) = ⟨3, by omega⟩ from Fin.ext (by dsimp only; rw [hc5])] at e; exact e
  · have e := hstep ⟨3, by omega⟩; rw [show (⟨(3 + 1) % cyc.length, Nat.mod_lt _ hpos⟩ : Fin cyc.length) = ⟨4, by omega⟩ from Fin.ext (by dsimp only; rw [hc5])] at e; exact e
  · have e := hstep ⟨4, by omega⟩; rw [show (⟨(4 + 1) % cyc.length, Nat.mod_lt _ hpos⟩ : Fin cyc.length) = ⟨0, by omega⟩ from Fin.ext (by dsimp only; rw [hc5])] at e; exact e

/-- Main theorem of Module A: Weighted Rank-3 Theorem.
    Every simple graph `G` with nonnegative `Nat` weights `w` (`totalW w > 0`)
    that is `K4`-free on the positive-weight support has an eligible pair
    `(X, Y)` with `9 * sumW w X + 3 * sumW w Y >= 4 * totalW w`. -/
theorem rank3_weighted {n : Nat} (G : Rel n) (hs : Simple G) (w : Fin n → Nat)
    (hw : 0 < totalW w)
    (hK4 : ∀ a b c d, 0 < w a → 0 < w b → 0 < w c → 0 < w d →
      G a b → G a c → G a d → G b c → G b d → G c d → False) :
    ∃ X Y : BSet n, Eligible G w X Y ∧ 9 * sumW w X + 3 * sumW w Y ≥ 4 * totalW w := by
  apply Classical.byContradiction; intro hnot
  have hstrict : ∀ X Y : BSet n, Eligible G w X Y → 9 * sumW w X + 3 * sumW w Y < 4 * totalW w :=
    fun X Y hel => by
      by_cases hge : 9 * sumW w X + 3 * sumW w Y ≥ 4 * totalW w
      · exact False.elim (hnot ⟨X, Y, hel, hge⟩)
      · omega
  let W := totalW w
  -- Basic degree bound: 9 * (W - deg x) < 4 * W, i.e., 5 * W < 9 * deg x
  have hdeg_G : ∀ x : Fin n, 0 < w x → 5 * W < 9 * wdeg G w x := fun x hwx => by
    let X : BSet n := fun v => decide (0 < w v) && !adjB G x v
    let Y : BSet n := singletonB x
    have hst := hstrict X Y ⟨
      fun v hv => by simp [X] at hv; exact hv.1,
      fun v hv => by simp [Y, singletonB] at hv; rw [hv]; exact hwx,
      ⟨x, by simp [X, hwx, (adjB_false_iff G _ _).mpr (hs.1 x)]⟩,
      ⟨x, by simp [Y, singletonB]⟩,
      fun a b ha hb hab => by
        simp [Y, singletonB] at hb; rw [hb] at hab
        simp [X] at ha; exact ((adjB_false_iff G _ _).mp ha.2) (hs.2 _ _ hab)⟩
    have hpart : sumW w X + wdeg G w x = W := by
      have aux : ∀ xs : List (Fin n),
          (xs.map (fun v => if X v then w v else 0)).sum +
          (xs.map (fun v => if nbrB G x v then w v else 0)).sum = (xs.map w).sum := by
        intro xs; induction xs with | nil => simp | cons a r ih =>
          simp only [List.map_cons, List.sum_cons]
          by_cases hwa : 0 < w a
          · cases ha : adjB G x a
            · simp only [X, nbrB, hwa, decide_true, Bool.true_and, ha, Bool.not_false, ↓reduceIte, Bool.false_eq_true, Nat.zero_add]; dsimp only [X, nbrB] at ih; omega
            · simp only [X, nbrB, hwa, decide_true, Bool.true_and, ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; dsimp only [X, nbrB] at ih; omega
          · have h0 : w a = 0 := by omega
            simp only [X, nbrB, h0, Nat.lt_irrefl, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
            cases adjB G x a <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] <;> exact ih
      exact aux _
    have hYp : 0 < sumW w Y := sumW_pos_of_mem w (by simp [Y, singletonB]) hwx
    omega
  -- Triangle-free upper bound: 3 * |S| < 2 * W
  have htf_bd : ∀ S : BSet n,
      (∀ a b c, 0 < w a → 0 < w b → 0 < w c → S a = true → S b = true → S c = true →
        G a b → G a c → G b c → False) →
      3 * sumW w S < 2 * W := fun S htf => by
    by_cases hp : 0 < sumW w S
    · obtain ⟨X, Y, ⟨⟨hXp, hYp, hXne, hYne, hnoE⟩, _⟩, hsc⟩ :=
        tf_eligible_pair G hs (restrictW w S) (by rwa [totalW_restrictW])
          (fun a b c ha hb hc => by
            simp only [restrictW] at ha hb hc
            have hSa : S a = true := by cases h : S a <;> simp [h] at ha; rfl
            have hSb : S b = true := by cases h : S b <;> simp [h] at hb; rfl
            have hSc : S c = true := by cases h : S c <;> simp [h] at hc; rfl
            simp [hSa] at ha; simp [hSb] at hb; simp [hSc] at hc
            exact htf a b c ha hb hc hSa hSb hSc)
      have hX_pos : ∀ v, X v = true → 0 < w v := fun v hv => by
        have := hXp v hv; simp [restrictW] at this; cases h : S v <;> simp [h] at this; exact this
      have hY_pos : ∀ v, Y v = true → 0 < w v := fun v hv => by
        have := hYp v hv; simp [restrictW] at this; cases h : S v <;> simp [h] at this; exact this
      have hX_le : sumW (restrictW w S) X ≤ sumW w X := sumW_mono_w (fun v => by simp [restrictW]; cases S v <;> simp) X
      have hY_le : sumW (restrictW w S) Y ≤ sumW w Y := sumW_mono_w (fun v => by simp [restrictW]; cases S v <;> simp) Y
      have hst := hstrict X Y ⟨hX_pos, hY_pos, hXne, hYne, hnoE⟩
      rw [totalW_restrictW] at hsc; omega
    · omega
  -- Max independent set Q, a := |Q|
  obtain ⟨Q, hQpos, hQind, hQmax, hQdom⟩ := exists_max_indep_w G hs w
  let a := sumW w Q
  have ha_pos : 0 < a := by
    obtain ⟨v0, _, hv0⟩ := exists_mem_pos_of_sumW_pos w (A := allB n) (by rwa [sumW_all])
    have := hQmax (singletonB v0) (fun v hv => by simp [singletonB] at hv; rw [hv]; exact hv0)
      (fun u v hu hv => by simp [singletonB] at hu hv; rw [hu, hv]; exact hs.1 v0)
    rw [sumW_singleton] at this; omega
  have ha_lt : 3 * a < W := by
    obtain ⟨q0, hq0⟩ := exists_mem_pos_of_sumW_pos w ha_pos
    have hst := hstrict Q Q ⟨hQpos, hQpos, ⟨q0, hq0.1⟩, ⟨q0, hq0.1⟩, hQind⟩
    change 9 * a + 3 * a < 4 * W at hst
    omega
  -- Common neighborhood inequality (A2): 9 * a > W + 9 * |miss(x, y)|
  have hA2 : ∀ x y : Fin n, 0 < w x → 0 < w y → G x y →
      W + 9 * sumW w (fun v => decide (0 < w v) && !adjB G x v && !adjB G y v) < 9 * a := by
    intro x y hwx hwy hxy
    let Pxy : BSet n := fun v => decide (0 < w v) && (adjB G x v && adjB G y v)
    have hPind : IsIndep G Pxy := fun u v hu hv huv => by
      simp only [Pxy, Bool.and_eq_true, decide_eq_true_eq, adjB_iff] at hu hv
      exact hK4 x y u v hwx hwy hu.1 hv.1 hxy hu.2.1 hv.2.1 hu.2.2 hv.2.2 huv
    have hPle : sumW w Pxy ≤ a := hQmax Pxy (fun v hv => by simp [Pxy] at hv; exact hv.1) hPind
    have hinc : wdeg G w x + wdeg G w y =
        sumW w (setUnion (nbrB G x) (nbrB G y)) + sumW w Pxy := by
      have h1 := sumW_union_add_inter w (nbrB G x) (nbrB G y)
      have heq : sumW w (setInter (nbrB G x) (nbrB G y)) = sumW w Pxy :=
        sumW_congr_on_pos w (fun v hwv => by simp [setInter, nbrB, Pxy, hwv])
      change sumW w (nbrB G x) + sumW w (nbrB G y) = _; omega
    have hcomp : sumW w (setUnion (nbrB G x) (nbrB G y)) +
        sumW w (fun v => decide (0 < w v) && !adjB G x v && !adjB G y v) = W := by
      have aux : ∀ xs : List (Fin n),
          (xs.map (fun v => if setUnion (nbrB G x) (nbrB G y) v then w v else 0)).sum +
          (xs.map (fun v => if decide (0 < w v) && !adjB G x v && !adjB G y v then w v else 0)).sum =
          (xs.map w).sum := by
        intro xs; induction xs with | nil => simp | cons u r ih =>
          simp only [List.map_cons, List.sum_cons]
          by_cases hwu : 0 < w u
          · cases h1 : adjB G x u <;> cases h2 : adjB G y u
            · simp only [setUnion, nbrB, h1, h2, Bool.or_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, hwu, decide_true, Bool.true_and, Bool.not_false]; dsimp only [setUnion, nbrB] at ih; omega
            · simp only [setUnion, nbrB, h1, h2, Bool.or_true, ↓reduceIte, hwu, decide_true, Bool.true_and, Bool.not_false, Bool.not_true, Bool.false_eq_true]; dsimp only [setUnion, nbrB] at ih; omega
            · simp only [setUnion, nbrB, h1, h2, Bool.true_or, ↓reduceIte, hwu, decide_true, Bool.true_and, Bool.not_true, Bool.false_and, Bool.false_eq_true]; dsimp only [setUnion, nbrB] at ih; omega
            · simp only [setUnion, nbrB, h1, h2, Bool.true_or, ↓reduceIte, hwu, decide_true, Bool.true_and, Bool.not_true, Bool.false_and, Bool.false_eq_true]; dsimp only [setUnion, nbrB] at ih; omega
          · have h0 : w u = 0 := by omega
            simp only [h0, Nat.lt_irrefl, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            cases setUnion (nbrB G x) (nbrB G y) u <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] <;> exact ih
      exact aux _
    have dx := hdeg_G x hwx; have dy := hdeg_G y hwy; omega
  -- Exterior O = V \ Q
  let O : BSet n := fun v => decide (0 < w v) && !Q v
  let m := sumW w O
  have hm_eq : m + a = W := by
    have aux : ∀ xs : List (Fin n),
        (xs.map (fun v => if O v then w v else 0)).sum +
        (xs.map (fun v => if Q v then w v else 0)).sum = (xs.map w).sum := by
      intro xs; induction xs with | nil => simp | cons u r ih =>
        simp only [List.map_cons, List.sum_cons]
        by_cases hwa : 0 < w u
        · cases hq : Q u
          · simp only [O, hwa, decide_true, Bool.true_and, hq, Bool.not_false, ↓reduceIte, Bool.false_eq_true]; dsimp only [O] at ih; omega
          · simp only [O, hwa, decide_true, Bool.true_and, hq, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; dsimp only [O] at ih; omega
        · have h0 : w u = 0 := by omega
          simp only [h0, O, Nat.lt_irrefl, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          cases Q u <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] <;> exact ih
    exact aux _
  let Z (x : Fin n) : BSet n := setInter Q (nbrB G x)
  let BlueEdge (u v : Fin n) : Prop :=
    O u = true ∧ O v = true ∧ G u v ∧ (∀ q, Z u q = true → Z v q = false)
  let RedEdge (u v : Fin n) : Prop :=
    O u = true ∧ O v = true ∧ G u v ∧ (∃ q, Z u q = true ∧ Z v q = true)
  -- Since 3 * m > 2 * W, O contains a triangle, hence (by Sun.red_triangle_free) a blue edge!
  have hex_blue : ∃ u v : Fin n, BlueEdge u v := by
    apply Classical.byContradiction; intro hno
    have htfO : 3 * sumW w O < 2 * W := htf_bd O (fun v0 v1 v2 hp0 hp1 hp2 hO0 hO1 hO2 e01 e02 e12 => by
      have hred : ∀ x y, O x = true → O y = true → G x y → ∃ q, Q q = true ∧ G q x ∧ G q y := by
        intro x y hx hy hxy
        by_cases h : ∃ q, Z x q = true ∧ Z y q = true
        · obtain ⟨q, h1, h2⟩ := h
          simp only [Z, setInter, nbrB, Bool.and_eq_true, adjB_iff] at h1 h2
          exact ⟨q, h1.1, hs.2 _ _ h1.2, hs.2 _ _ h2.2⟩
        · exact False.elim (hno ⟨x, y, hx, hy, hxy, fun q hq => by
            cases hq2 : Z y q; rfl; exact False.elim (h ⟨q, hq, hq2⟩)⟩)
      obtain ⟨w0, hq0, hw01, hw02⟩ := hred v1 v2 hO1 hO2 e12
      obtain ⟨w1, hq1, hw10, hw12⟩ := hred v0 v2 hO0 hO2 e02
      obtain ⟨w2, hq2, hw20, hw21⟩ := hred v0 v1 hO0 hO1 e01
      simp only [O, Bool.and_eq_true, Bool.not_eq_true'] at hO0 hO1 hO2
      exact red_triangle_free G hs w hw hK4 hstrict Q hQpos hQind hQmax
        v0 v1 v2 hp0 hp1 hp2 hO0.2 hO1.2 hO2.2 e01 e02 e12 w0 w1 w2 hq0 hq1 hq2 hw01 hw02 hw10 hw12 hw20 hw21)
    omega
  -- Bounds on t_x = |Z_x| and a: W < 9 * t_x, 2 * W < 9 * a < 3 * W
  have ht_gt : ∀ x : Fin n, O x = true → W < 9 * sumW w (Z x) := fun x hx => by
    simp only [O, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hx
    obtain ⟨q, hq, hxq⟩ := hQdom x hx.1 hx.2
    have hmiss_ge : a - sumW w (Z x) ≤ sumW w (fun v => decide (0 < w v) && !adjB G x v && !adjB G q v) := by
      have hdiff := sumW_diff_add_inter w Q (nbrB G x)
      have hsub : ∀ v, 0 < w v → setDiff Q (nbrB G x) v = true →
          (decide (0 < w v) && !adjB G x v && !adjB G q v) = true := fun v hwv hv => by
        simp only [setDiff, nbrB, Bool.and_eq_true, Bool.not_eq_true'] at hv
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
        exact ⟨⟨hwv, hv.2⟩, (adjB_false_iff G q v).mpr (hQind q v hq hv.1)⟩
      have hle := sumW_le_of_sub_pos w hsub
      change sumW w (setDiff Q (nbrB G x)) + sumW w (Z x) = a at hdiff; omega
    have ha2 := hA2 x q hx.1 (hQpos q hq) hxq; omega
  have hdisj_Z : ∀ u v : Fin n, BlueEdge u v → sumW w (Z u) + sumW w (Z v) ≤ a := fun u v hb => by
    have h := sumW_union_disj w (A := Z u) (B := Z v) (fun q ⟨h1, h2⟩ => by rw [hb.2.2.2 q h1] at h2; cases h2)
    have hle := sumW_le_of_sub w (A := setUnion (Z u) (Z v)) (B := Q) (fun q hq => by
      simp [setUnion, Z, setInter] at hq; rcases hq with h' | h' <;> exact h'.1)
    omega
  have ha_gt : 2 * W < 9 * a := by
    obtain ⟨u, v, hb⟩ := hex_blue
    have := ht_gt u hb.1; have := ht_gt v hb.2.1; have := hdisj_Z u v hb; omega
  -- Minimum t := min_{x ∈ O} |Z x|
  have hO_ne : ∃ x : Fin n, O x = true := by obtain ⟨u, _, hb⟩ := hex_blue; exact ⟨u, hb.1⟩
  obtain ⟨t, ⟨xt, hOxt, ht_eq⟩, ht_min⟩ := exists_min_nat (fun m' => ∃ x, O x = true ∧ sumW w (Z x) = m')
    (by obtain ⟨x, hx⟩ := hO_ne; exact ⟨sumW w (Z x), x, hx, rfl⟩)
  have ht_gt_W : W < 9 * t := ht_eq ▸ ht_gt xt hOxt
  have h2t_le_a : 2 * t ≤ a := by
    obtain ⟨u, v, hb⟩ := hex_blue
    have := ht_min (sumW w (Z u)) ⟨u, hb.1, rfl⟩
    have := ht_min (sumW w (Z v)) ⟨v, hb.2.1, rfl⟩
    have := hdisj_Z u v hb; omega
  -- Red & blue neighborhoods in O
  let Dx (x : Fin n) : BSet n := by classical exact fun v => O v && decide (RedEdge x v)
  let Bx (x : Fin n) : BSet n := by classical exact fun v => O v && decide (BlueEdge x v)
  have hA3_single : ∀ x : Fin n, O x = true → W + 9 * a < 9 * sumW w (Dx x) + 6 * sumW w (Z x) := by
    intro x hx
    have hxpos : 0 < w x := by simp [O] at hx; exact hx.1
    have hZne : NonemptyB (Z x) := by
      have := ht_gt x hx
      obtain ⟨q, hq, _⟩ := exists_mem_pos_of_sumW_pos w (A := Z x) (by omega); exact ⟨q, hq⟩
    have hst := hstrict (setUnion Q (Bx x)) (Z x) ⟨
      fun v hv => by simp [setUnion, Bx, O] at hv; rcases hv with h | h; exact hQpos v h; exact h.1.1,
      fun v hv => by simp [Z, setInter] at hv; exact hQpos v hv.1,
      by obtain ⟨q, hq⟩ := hZne; exact ⟨q, by simp [setUnion]; left; simp [Z, setInter] at hq; exact hq.1⟩,
      hZne,
      fun u v hu hv => by
        simp [setUnion] at hu
        rcases hu with huQ | huB
        · exact hQind u v huQ (by simp [Z, setInter] at hv; exact hv.1)
        · classical simp [Bx] at huB
          intro huv
          have hvu : Z u v = true := by simp [Z, setInter, nbrB]; exact ⟨by simp [Z, setInter] at hv; exact hv.1, (adjB_iff G _ _).mpr huv⟩
          have hf := huB.2.2.2.2 v hv
          rw [hvu] at hf; cases hf⟩
    have hdisj_QB : sumW w (setUnion Q (Bx x)) = a + sumW w (Bx x) :=
      sumW_union_disj w (fun v ⟨h1, h2⟩ => by simp [Bx, O, h1] at h2)
    have hpart_x : sumW w (Z x) + sumW w (Dx x) + sumW w (Bx x) = wdeg G w x := by
      have hst3 : ∀ a1 a2 a3 a4 s1 s2 s3 s4 : Nat,
          s1 + s2 + s3 = s4 → a1 + a2 + a3 = a4 → (a1 + s1) + (a2 + s2) + (a3 + s3) = a4 + s4 := by
        intro a1 a2 a3 a4 s1 s2 s3 s4 h1 h2; omega
      have aux : ∀ xs : List (Fin n),
          (xs.map (fun v => if Z x v then w v else 0)).sum +
          (xs.map (fun v => if Dx x v then w v else 0)).sum +
          (xs.map (fun v => if Bx x v then w v else 0)).sum =
          (xs.map (fun v => if nbrB G x v then w v else 0)).sum := by
        intro xs; induction xs with | nil => simp | cons v r ih =>
          simp only [List.map_cons, List.sum_cons]
          refine hst3 _ _ _ _ _ _ _ _ ih ?_
          by_cases hwv : 0 < w v
          · by_cases hvQ : Q v = true
            · have hD : Dx x v = false := by simp [Dx, O, hvQ]
              have hB : Bx x v = false := by simp [Bx, O, hvQ]
              cases ha : adjB G x v <;> simp [Z, setInter, nbrB, hvQ, hD, hB, ha]
            · have hvO : O v = true := by simp [O, hwv, hvQ]
              have hZv : Z x v = false := by simp [Z, setInter, hvQ]
              cases ha : adjB G x v
              · have hD : Dx x v = false := by classical simp [Dx, RedEdge, (adjB_false_iff G _ _).mp ha]
                have hB : Bx x v = false := by classical simp [Bx, BlueEdge, (adjB_false_iff G _ _).mp ha]
                simp [hZv, hD, hB, nbrB, ha]
              · have hxv := (adjB_iff G _ _).mp ha
                by_cases hsh : ∃ q, Z x q = true ∧ Z v q = true
                · have hD : Dx x v = true := by classical simp [Dx, hvO, RedEdge, hx, hxv, hsh]
                  have hB : Bx x v = false := by
                    classical
                    simp only [Bx, hvO, Bool.true_and, decide_eq_false_iff_not]
                    intro hb; obtain ⟨q, h1, h2⟩ := hsh; rw [hb.2.2.2 q h1] at h2; cases h2
                  simp [hZv, hD, hB, nbrB, ha]
                · have hD : Dx x v = false := by classical simp [Dx, RedEdge, hsh]
                  have hB : Bx x v = true := by
                    classical
                    simp only [Bx, hvO, Bool.true_and, decide_eq_true_eq]
                    exact ⟨hx, hvO, hxv, fun q hq => by cases hvq : Z v q; rfl; exact False.elim (hsh ⟨q, hq, hvq⟩)⟩
                  simp [hZv, hD, hB, nbrB, ha]
          · have h0 : w v = 0 := by omega
            simp [h0]
      exact aux _
    have hdx := hdeg_G x hxpos
    omega
  have hA3_blue : ∀ x y : Fin n, BlueEdge x y → 2 * W + 12 * a < 9 * sumW w (Dx x) + 9 * sumW w (Dx y) := by
    intro x y hb
    have h1 := hA3_single x hb.1; have h2 := hA3_single y hb.2.1; have h3 := hdisj_Z x y hb; omega
  -- Case split: is the red graph R bipartite on O?
  let RedR : Rel n := RedEdge
  have hRedR_s : Simple RedR := ⟨fun v h => hs.1 v h.2.2.1, fun u v h => ⟨h.2.1, h.1, hs.2 _ _ h.2.2.1, by obtain ⟨q, h1, h2⟩ := h.2.2.2; exact ⟨q, h2, h1⟩⟩⟩
  have hRedR_tf : TriangleFree RedR := fun v0 v1 v2 h01 h02 h12 => by
    obtain ⟨w2, h20, h21⟩ := h01.2.2.2
    obtain ⟨w1, h10, h12'⟩ := h02.2.2.2
    obtain ⟨w0, h01', h02'⟩ := h12.2.2.2
    have hO0 := h01.1; have hO1 := h01.2.1; have hO2 := h02.2.1
    simp only [O, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hO0 hO1 hO2
    simp only [Z, setInter, nbrB, Bool.and_eq_true, adjB_iff] at h20 h21 h10 h12' h01' h02'
    exact red_triangle_free G hs w hw hK4 hstrict Q hQpos hQind hQmax
      v0 v1 v2 hO0.1 hO1.1 hO2.1 hO0.2 hO1.2 hO2.2 h01.2.2.1 h02.2.2.1 h12.2.2.1
      w0 w1 w2 h01'.1 h10.1 h20.1 (hs.2 _ _ h01'.2) (hs.2 _ _ h02'.2) (hs.2 _ _ h10.2) (hs.2 _ _ h12'.2) (hs.2 _ _ h20.2) (hs.2 _ _ h21.2)
  by_cases hbip : ∃ A : BSet n,
      (∀ u v, O u = true → O v = true → A u = true → A v = true → ¬ RedR u v) ∧
      (∀ u v, O u = true → O v = true → A u = false → A v = false → ¬ RedR u v)
  · -- Section A.5: bipartite red graph
    obtain ⟨Apart, hA_noR, hB_noR⟩ := hbip
    let A := setInter O Apart
    let B := setDiff O Apart
    have hAB_part : sumW w A + sumW w B = m := by
      have h := sumW_diff_add_inter w O Apart; change sumW w B + sumW w A = m at h; omega
    -- WLOG A has weight > a (swap A and B if needed)
    have hbip_contra : ∀ (P1 P2 : BSet n),
        (∀ v, P1 v = true → O v = true) → (∀ v, P2 v = true → O v = true) →
        (∀ v, O v = true → (P1 v = true ↔ P2 v = false)) →
        sumW w P1 + sumW w P2 = m →
        (∀ u v, P1 u = true → P1 v = true → ¬ RedR u v) →
        (∀ u v, P2 u = true → P2 v = true → ¬ RedR u v) →
        a < sumW w P1 → False := by
      intro P1 P2 hP1O hP2O hcompl hsum hP1_noR hP2_noR hP1_gt
      have hP1_edge : ∃ x y, BlueEdge x y ∧ P1 x = true ∧ P1 y = true := by
        apply Classical.byContradiction; intro hno
        have hle := hQmax P1 (fun v hv => by have := hP1O v hv; simp [O] at this; exact this.1)
          (fun x y hx hy hxy => by
            by_cases hsh : ∃ q, Z x q = true ∧ Z y q = true
            · exact hP1_noR x y hx hy ⟨hP1O x hx, hP1O y hy, hxy, hsh⟩
            · exact hno ⟨x, y, ⟨hP1O x hx, hP1O y hy, hxy, fun q hq => by cases hq2 : Z y q; rfl; exact False.elim (hsh ⟨q, hq, hq2⟩)⟩, hx, hy⟩)
        omega
      obtain ⟨x, y, hxy_b, hx1, hy1⟩ := hP1_edge
      have hDx_sub : ∀ v, Dx x v = true → P2 v = true := fun v hv => by
        classical simp [Dx] at hv
        cases hp : P2 v
        · have := (hcompl v hv.1).mpr hp; exact False.elim (hP1_noR x v hx1 this hv.2)
        · rfl
      have hDy_sub : ∀ v, Dx y v = true → P2 v = true := fun v hv => by
        classical simp [Dx] at hv
        cases hp : P2 v
        · have := (hcompl v hv.1).mpr hp; exact False.elim (hP1_noR y v hy1 this hv.2)
        · rfl
      have hP2_ge : sumW w (Dx x) + sumW w (Dx y) ≤ sumW w P2 + a := by
        have hinc := sumW_union_add_inter w (Dx x) (Dx y)
        have hu_le := sumW_le_of_sub w (A := setUnion (Dx x) (Dx y)) (B := P2) (fun v hv => by
          simp [setUnion] at hv; rcases hv with h | h; exact hDx_sub v h; exact hDy_sub v h)
        have hIind : IsIndep G (setInter (Dx x) (Dx y)) := fun u v hu hv huv => by
          classical simp [setInter, Dx, RedEdge, O] at hu hv
          have hxpos : 0 < w x := by have h := hxy_b.1; simp [O] at h; exact h.1
          have hypos : 0 < w y := by have h := hxy_b.2.1; simp [O] at h; exact h.1
          exact hK4 x y u v hxpos hypos
            hu.1.1.1 hv.1.1.1 hxy_b.2.2.1 hu.1.2.2.2.1 hv.1.2.2.2.1 hu.2.2.2.2.1 hv.2.2.2.2.1 huv
        have hi_le := hQmax (setInter (Dx x) (Dx y)) (fun v hv => by classical simp [setInter, Dx, O] at hv; exact hv.1.1.1) hIind
        omega
      have hP2_gt : a < sumW w P2 := by have := hA3_blue x y hxy_b; omega
      have hP2_edge : ∃ u v, BlueEdge u v ∧ P2 u = true ∧ P2 v = true := by
        apply Classical.byContradiction; intro hno
        have hle := hQmax P2 (fun v hv => by have := hP2O v hv; simp [O] at this; exact this.1)
          (fun u v hu hv huv => by
            by_cases hsh : ∃ q, Z u q = true ∧ Z v q = true
            · exact hP2_noR u v hu hv ⟨hP2O u hu, hP2O v hv, huv, hsh⟩
            · exact hno ⟨u, v, ⟨hP2O u hu, hP2O v hv, huv, fun q hq => by cases hq2 : Z v q; rfl; exact False.elim (hsh ⟨q, hq, hq2⟩)⟩, hu, hv⟩)
        omega
      obtain ⟨u, v, huv_b, hu2, hv2⟩ := hP2_edge
      -- 2x2 matching between (Zx, Zy) and (Zu, Zv)
      have hno3 : ∀ p1 p2 p3 : Fin n, O p1 = true → O p2 = true → O p3 = true →
          (∀ q, Z p1 q = true → Z p2 q = false) → (∀ q, Z p1 q = true → Z p3 q = false) →
          (∀ q, Z p2 q = true → Z p3 q = false) → False := fun p1 p2 p3 h1 h2 h3 d12 d13 d23 => by
        have hu1 := sumW_union_disj w (A := Z p1) (B := Z p2) (fun q ⟨a', b'⟩ => by rw [d12 q a'] at b'; cases b')
        have hu2' := sumW_union_disj w (A := setUnion (Z p1) (Z p2)) (B := Z p3) (fun q ⟨a', b'⟩ => by
          simp [setUnion] at a'; rcases a' with a' | a'
          · rw [d13 q a'] at b'; cases b'
          · rw [d23 q a'] at b'; cases b')
        have hle := sumW_le_of_sub w (A := setUnion (setUnion (Z p1) (Z p2)) (Z p3)) (B := Q)
          (fun q hq => by simp [setUnion, Z, setInter] at hq; rcases hq with (h' | h') | h' <;> exact h'.1)
        have := ht_gt p1 h1; have := ht_gt p2 h2; have := ht_gt p3 h3; omega
      have hmatch : ∃ q r : Fin n, Q q = true ∧ Q r = true ∧
          ((G x q ∧ G y r ∧ G u q ∧ G v r) ∨ (G x q ∧ G y r ∧ G v q ∧ G u r)) := by
        have hhit : ∀ (p1 p2 p3 : Fin n), O p1 = true → O p2 = true → O p3 = true →
            (∀ q, Z p2 q = true → Z p3 q = false) →
            (∃ q, Z p1 q = true ∧ Z p2 q = true) ∨ (∃ q, Z p1 q = true ∧ Z p3 q = true) := by
          intro p1 p2 p3 h1 h2 h3 d23
          apply Classical.byContradiction; intro hno
          exact hno3 p1 p2 p3 h1 h2 h3
            (fun q hq => by cases hq2 : Z p2 q; rfl; exact False.elim (hno (.inl ⟨q, hq, hq2⟩)))
            (fun q hq => by cases hq3 : Z p3 q; rfl; exact False.elim (hno (.inr ⟨q, hq, hq3⟩))) d23
        have m_xu := hhit x u v hxy_b.1 huv_b.1 huv_b.2.1 huv_b.2.2.2
        have m_yu := hhit y u v hxy_b.2.1 huv_b.1 huv_b.2.1 huv_b.2.2.2
        have m_ux := hhit u x y huv_b.1 hxy_b.1 hxy_b.2.1 hxy_b.2.2.2
        have m_vx := hhit v x y huv_b.2.1 hxy_b.1 hxy_b.2.1 hxy_b.2.2.2
        rcases m_xu with ⟨q, hqx, hqu⟩ | ⟨q, hqx, hqv⟩
        · rcases m_yu with ⟨r, hry, hru⟩ | ⟨r, hry, hrv⟩
          · rcases m_vx with ⟨r', hvr', hxr'⟩ | ⟨r', hvr', hyr'⟩
            · simp only [Z, setInter, nbrB, Bool.and_eq_true, adjB_iff] at hry hru hvr' hxr'
              exact ⟨r', r, hxr'.1, hry.1, .inr ⟨hxr'.2, hry.2, hvr'.2, hru.2⟩⟩
            · simp only [Z, setInter, nbrB, Bool.and_eq_true, adjB_iff] at hqx hqu hyr' hvr'
              exact ⟨q, r', hqx.1, hyr'.1, .inl ⟨hqx.2, hyr'.2, hqu.2, hvr'.2⟩⟩
          · simp only [Z, setInter, nbrB, Bool.and_eq_true, adjB_iff] at hqx hqu hry hrv
            exact ⟨q, r, hqx.1, hry.1, .inl ⟨hqx.2, hry.2, hqu.2, hrv.2⟩⟩
        · rcases m_yu with ⟨r, hry, hru⟩ | ⟨r, hry, hrv⟩
          · simp only [Z, setInter, nbrB, Bool.and_eq_true, adjB_iff] at hqx hqv hry hru
            exact ⟨q, r, hqx.1, hry.1, .inr ⟨hqx.2, hry.2, hqv.2, hru.2⟩⟩
          · rcases m_ux with ⟨r', hur', hxr'⟩ | ⟨r', hur', hyr'⟩
            · simp only [Z, setInter, nbrB, Bool.and_eq_true, adjB_iff] at hry hrv hur' hxr'
              exact ⟨r', r, hxr'.1, hry.1, .inl ⟨hxr'.2, hry.2, hur'.2, hrv.2⟩⟩
            · simp only [Z, setInter, nbrB, Bool.and_eq_true, adjB_iff] at hqx hqv hyr' hur'
              exact ⟨q, r', hqx.1, hyr'.1, .inr ⟨hqx.2, hyr'.2, hqv.2, hur'.2⟩⟩
      -- Final common-neighborhood contradiction for q, r!
      obtain ⟨q, r, hq, hr, hpair⟩ := hmatch
      have hpair' : ∃ u' v' : Fin n, BlueEdge u' v' ∧ P2 u' = true ∧ P2 v' = true ∧
          G x q ∧ G y r ∧ G u' q ∧ G v' r := by
        rcases hpair with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
        · exact ⟨u, v, huv_b, hu2, hv2, h1, h2, h3, h4⟩
        · exact ⟨v, u, ⟨huv_b.2.1, huv_b.1, hs.2 _ _ huv_b.2.2.1, fun q' h' => by cases h2' : Z u q'; rfl; rw [huv_b.2.2.2 q' h2'] at h'; cases h'⟩, hv2, hu2, h1, h2, h3, h4⟩
      obtain ⟨u', v', huv', hu'2, hv'2, hxq, hyr, hu'q, hv'r⟩ := hpair'
      let Nqr : BSet n := fun z => decide (0 < w z) && (adjB G q z && adjB G r z)
      have hNqr_O : ∀ z, Nqr z = true → O z = true := fun z hz => by
        simp only [Nqr, Bool.and_eq_true, decide_eq_true_eq, adjB_iff] at hz
        simp only [O, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
        refine ⟨hz.1, ?_⟩; cases hq' : Q z; rfl; exact False.elim (hQind q z hq hq' hz.2.1)
      have hsub1 : ∀ z, 0 < w z → setInter Nqr P1 z = true →
          (decide (0 < w z) && !adjB G x z && !adjB G y z) = true := fun z hwz hz => by
        simp only [setInter, Nqr, Bool.and_eq_true, decide_eq_true_eq, adjB_iff] at hz
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
        refine ⟨⟨hwz, (adjB_false_iff G _ _).mpr (fun hxz => hP1_noR x z hx1 hz.2 ⟨hP1O x hx1, hP1O z hz.2, hxz, ⟨q, by simp [Z, setInter, nbrB, hq, (adjB_iff G _ _).mpr hxq], by simp [Z, setInter, nbrB, hq, (adjB_iff G _ _).mpr (hs.2 _ _ hz.1.2.1)]⟩⟩)⟩,
          (adjB_false_iff G _ _).mpr (fun hyz => hP1_noR y z hy1 hz.2 ⟨hP1O y hy1, hP1O z hz.2, hyz, ⟨r, by simp [Z, setInter, nbrB, hr, (adjB_iff G _ _).mpr hyr], by simp [Z, setInter, nbrB, hr, (adjB_iff G _ _).mpr (hs.2 _ _ hz.1.2.2)]⟩⟩)⟩
      have hsub2 : ∀ z, 0 < w z → setInter Nqr P2 z = true →
          (decide (0 < w z) && !adjB G u' z && !adjB G v' z) = true := fun z hwz hz => by
        simp only [setInter, Nqr, Bool.and_eq_true, decide_eq_true_eq, adjB_iff] at hz
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
        refine ⟨⟨hwz, (adjB_false_iff G _ _).mpr (fun huz => hP2_noR u' z hu'2 hz.2 ⟨hP2O u' hu'2, hP2O z hz.2, huz, ⟨q, by simp [Z, setInter, nbrB, hq, (adjB_iff G _ _).mpr hu'q], by simp [Z, setInter, nbrB, hq, (adjB_iff G _ _).mpr (hs.2 _ _ hz.1.2.1)]⟩⟩)⟩,
          (adjB_false_iff G _ _).mpr (fun hvz => hP2_noR v' z hv'2 hz.2 ⟨hP2O v' hv'2, hP2O z hz.2, hvz, ⟨r, by simp [Z, setInter, nbrB, hr, (adjB_iff G _ _).mpr hv'r], by simp [Z, setInter, nbrB, hr, (adjB_iff G _ _).mpr (hs.2 _ _ hz.1.2.2)]⟩⟩)⟩
      have hNqr_le : sumW w Nqr ≤ sumW w (setInter Nqr P1) + sumW w (setInter Nqr P2) := by
        have hdisj : sumW w (setUnion (setInter Nqr P1) (setInter Nqr P2)) = sumW w (setInter Nqr P1) + sumW w (setInter Nqr P2) :=
          sumW_union_disj w (fun z ⟨h1, h2⟩ => by
            simp only [setInter, Bool.and_eq_true] at h1 h2
            have := (hcompl z (hNqr_O z h1.1)).mp h1.2; rw [h2.2] at this; cases this)
        rw [← hdisj]
        refine sumW_le_of_sub w (fun z hz => by
          simp only [setUnion, setInter, Bool.or_eq_true, Bool.and_eq_true]
          cases hp : P2 z
          · exact .inl ⟨hz, (hcompl z (hNqr_O z hz)).mpr hp⟩
          · exact .inr ⟨hz, rfl⟩)
      have hNqr_ge : wdeg G w q + wdeg G w r ≤ m + sumW w Nqr := by
        have h1 := sumW_union_add_inter w (nbrB G q) (nbrB G r)
        have hU_le : sumW w (setUnion (nbrB G q) (nbrB G r)) ≤ m :=
          sumW_le_of_sub_pos w (fun z hwz hz => by
            simp only [setUnion, nbrB, Bool.or_eq_true, adjB_iff] at hz
            simp only [O, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
            refine ⟨hwz, ?_⟩; cases hz' : Q z; rfl
            rcases hz with h | h
            · exact False.elim (hQind q z hq hz' h)
            · exact False.elim (hQind r z hr hz' h))
        have hI_eq : sumW w (setInter (nbrB G q) (nbrB G r)) = sumW w Nqr :=
          sumW_congr_on_pos w (fun z hwz => by simp [setInter, nbrB, Nqr, hwz])
        change sumW w (nbrB G q) + sumW w (nbrB G r) ≤ _; omega
      have h1 := sumW_le_of_sub_pos w hsub1
      have h2 := sumW_le_of_sub_pos w hsub2
      have hA2_1 := hA2 x y (by have h := hxy_b.1; simp [O] at h; exact h.1) (by have h := hxy_b.2.1; simp [O] at h; exact h.1) hxy_b.2.2.1
      have hA2_2 := hA2 u' v' (by have h := huv'.1; simp [O] at h; exact h.1) (by have h := huv'.2.1; simp [O] at h; exact h.1) huv'.2.2.1
      have hdq := hdeg_G q (hQpos q hq)
      have hdr := hdeg_G r (hQpos r hr)
      omega
    by_cases hAgt : a < sumW w A
    · exact hbip_contra A B (fun v hv => by simp [A, setInter] at hv; exact hv.1)
        (fun v hv => by simp [B, setDiff] at hv; exact hv.1)
        (fun v hv => by
          have hv' : (A v = true ↔ B v = false) := by
            simp only [A, B, setInter, setDiff, hv, Bool.true_and, Bool.not_eq_false']
          exact hv')
        hAB_part
        (fun u v hu hv => by simp [A, setInter] at hu hv; exact hA_noR u v hu.1 hv.1 hu.2 hv.2)
        (fun u v hu hv => by simp [B, setDiff] at hu hv; exact hB_noR u v hu.1 hv.1 hu.2 hv.2) hAgt
    · have hBgt : a < sumW w B := by omega
      exact hbip_contra B A (fun v hv => by simp [B, setDiff] at hv; exact hv.1)
        (fun v hv => by simp [A, setInter] at hv; exact hv.1)
        (fun v hv => by
          have hv' : (B v = true ↔ A v = false) := by
            simp only [A, B, setInter, setDiff, hv, Bool.true_and, Bool.not_eq_true']
          exact hv')
        (by omega)
        (fun u v hu hv => by simp [B, setDiff] at hu hv; exact hB_noR u v hu.1 hv.1 hu.2 hv.2)
        (fun u v hu hv => by simp [A, setInter] at hu hv; exact hA_noR u v hu.1 hv.1 hu.2 hv.2) hBgt
  · -- Section A.6: nonbipartite red graph
    let low : BSet n := by classical exact fun v => O v && decide (∃ u, BlueEdge v u)
    let high : BSet n := fun v => O v && !low v
    let ell := sumW w low
    have hlow_high : sumW w high + ell = m := by
      have hst2 : ∀ a1 a2 a3 s1 s2 s3 : Nat, s1 + s2 = s3 → a1 + a2 = a3 → (a1 + s1) + (a2 + s2) = a3 + s3 := by
        intro a1 a2 a3 s1 s2 s3 h1 h2; omega
      have aux : ∀ xs : List (Fin n),
          (xs.map (fun v => if high v then w v else 0)).sum +
          (xs.map (fun v => if low v then w v else 0)).sum =
          (xs.map (fun v => if O v then w v else 0)).sum := by
        intro xs; induction xs with | nil => simp | cons v r ih =>
          simp only [List.map_cons, List.sum_cons]
          refine hst2 _ _ _ _ _ _ ih ?_
          cases hO : O v <;> cases hl : low v
          · simp only [high, hO, hl, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          · simp [low, hO] at hl
          · simp only [high, hO, hl, Bool.true_and, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          · simp only [high, hO, hl, Bool.true_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact aux _
    -- Bound (A4): 9 * ell < 4 * W
    have hell_lt : 9 * ell < 4 * W := by
      have hnonE_dc : ((List.finRange n).map (fun v => if low v then w v * sumW w (setDiff Q (Z v)) else 0)).sum =
          ((List.finRange n).map (fun q => if Q q then w q * sumW w (fun v => low v && !adjB G v q) else 0)).sum := by
        have h := double_count_w w low Q (fun v q => !adjB G v q)
        have h1 : ((List.finRange n).map (fun v => if low v then w v * sumW w (fun q => Q q && !adjB G v q) else 0)).sum =
            ((List.finRange n).map (fun v => if low v then w v * sumW w (setDiff Q (Z v)) else 0)).sum :=
          lcongR _ _ _ (fun v _ => by
            cases low v
            · rfl
            · simp only [↓reduceIte]; congr 1
              exact sumW_congr _ (fun q => by
                cases hq : Q q <;> cases ha : adjB G v q <;> simp [setDiff, Z, setInter, nbrB, hq, ha]))
        rw [← h1]; exact h
      have hlo_dc : t * ell ≤ ((List.finRange n).map (fun v => if low v then w v * sumW w (setDiff Q (Z v)) else 0)).sum :=
        sumW_const_lb w low (fun v => sumW w (setDiff Q (Z v))) t (fun v hv _ => by
          classical simp [low] at hv
          obtain ⟨u, hbu⟩ := hv.2
          have hdisj := hdisj_Z v u hbu
          have hdiff := sumW_diff_add_inter w Q (Z v)
          have hieq : sumW w (setInter Q (Z v)) = sumW w (Z v) := sumW_congr _ (fun q => by
            cases hq : Q q <;> simp [setInter, Z, hq])
          have htu := ht_min (sumW w (Z u)) ⟨u, hbu.2.1, rfl⟩
          omega)
      have hhi_dc : 9 * ((List.finRange n).map (fun q => if Q q then w q * sumW w (fun v => low v && !adjB G v q) else 0)).sum <
          a * (4 * W - 9 * a) := by
        have hper : ∀ q : Fin n, Q q = true → 0 < w q → 9 * sumW w (fun v => low v && !adjB G v q) < 4 * W - 9 * a := by
          intro q hq hwq
          let Xq : BSet n := fun v => decide (0 < w v) && !adjB G q v
          have hst := hstrict Xq (singletonB q) ⟨
            fun v hv => by simp [Xq] at hv; exact hv.1,
            fun v hv => by simp [singletonB] at hv; rw [hv]; exact hwq,
            ⟨q, by simp [Xq, hwq, (adjB_false_iff G _ _).mpr (hs.1 q)]⟩,
            ⟨q, by simp [singletonB]⟩,
            fun u v hu hv huv => by
              simp [singletonB] at hv; rw [hv] at huv
              simp [Xq] at hu; exact ((adjB_false_iff G _ _).mp hu.2) (hs.2 _ _ huv)⟩
          have hqp : 0 < sumW w (singletonB q) := sumW_pos_of_mem w (by simp [singletonB]) hwq
          have h9Xq : 9 * sumW w Xq < 4 * W := by omega
          have hsub : sumW w (fun v => low v && !adjB G v q) + a ≤ sumW w Xq := by
            have hdisj := sumW_union_disj w (A := fun v => low v && !adjB G v q) (B := Q)
              (fun v ⟨h1, h2⟩ => by simp only [Bool.and_eq_true] at h1; classical simp [low, O, h2] at h1)
            have hle := sumW_le_of_sub_pos w (A := setUnion (fun v => low v && !adjB G v q) Q) (B := Xq)
              (fun v hwv hv => by
                simp only [setUnion, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hv
                simp only [Xq, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
                rcases hv with ⟨_, hnq⟩ | hvQ
                · exact ⟨hwv, (adjB_false_iff G _ _).mpr (fun h => ((adjB_false_iff G _ _).mp hnq) (hs.2 _ _ h))⟩
                · exact ⟨hwv, (adjB_false_iff G _ _).mpr (hQind q v hq hvQ)⟩)
            omega
          omega
        have aux : ∀ xs : List (Fin n),
            (xs.map (fun q => if Q q then w q else 0)).sum > 0 →
            9 * (xs.map (fun q => if Q q then w q * sumW w (fun v => low v && !adjB G v q) else 0)).sum <
            (xs.map (fun q => if Q q then w q else 0)).sum * (4 * W - 9 * a) := by
          intro xs hpos; induction xs with
          | nil => simp at hpos
          | cons q r ih =>
            simp only [List.map_cons, List.sum_cons, Nat.mul_add, Nat.add_mul]
            cases hq : Q q
            · simp; exact ih (by simpa [hq] using hpos)
            · simp only [↓reduceIte]
              have hwq := hQpos q hq
              have hq_lt := hper q hq hwq
              have hmul1 : 9 * (w q * sumW w (fun v => low v && !adjB G v q)) < w q * (4 * W - 9 * a) := by
                rw [Nat.mul_left_comm]; exact Nat.mul_lt_mul_of_pos_left hq_lt hwq
              by_cases hr0 : (r.map (fun q' => if Q q' then w q' else 0)).sum > 0
              · have := ih hr0; omega
              · have h0 : (r.map (fun q' => if Q q' then w q' else 0)).sum = 0 := by omega
                have hr_le : ∀ l : List (Fin n), (l.map (fun q' => if Q q' then w q' else 0)).sum = 0 →
                    (l.map (fun q' => if Q q' then w q' * sumW w (fun v => low v && !adjB G v q') else 0)).sum = 0 := by
                  intro l hl; induction l with
                  | nil => simp
                  | cons u t iht =>
                    simp only [List.map_cons, List.sum_cons] at hl ⊢
                    cases hu : Q u <;> simp [hu] at hl ⊢
                    · exact iht hl
                    · exact ⟨by rw [hl.1, Nat.zero_mul], iht hl.2⟩
                rw [hr_le r h0]; omega
        exact aux (List.finRange n) ha_pos
      have hAMGM : 9 * a * (4 * W - 9 * a) ≤ 4 * W * W := by
        -- (2*W - 9*a)^2 >= 0
        by_cases hle : 9 * a ≤ 2 * W
        · let d := 2 * W - 9 * a
          have h1 : 9 * a = 2 * W - d := by omega
          have h2 : 4 * W - 9 * a = 2 * W + d := by omega
          rw [h2, h1]
          have h3 : (2 * W - d) * (2 * W + d) + d * d = (2 * W) * (2 * W) := by
            have h4 : (2 * W - d) + d = 2 * W := by omega
            calc (2 * W - d) * (2 * W + d) + d * d
                = (2 * W - d) * (2 * W) + (2 * W - d) * d + d * d := by rw [Nat.mul_add]
              _ = (2 * W - d) * (2 * W) + ((2 * W - d) + d) * d := by rw [Nat.add_assoc, ← Nat.add_mul]
              _ = (2 * W - d) * (2 * W) + (2 * W) * d := by rw [h4]
              _ = (2 * W) * (2 * W - d) + (2 * W) * d := by rw [Nat.mul_comm (2 * W - d)]
              _ = (2 * W) * ((2 * W - d) + d) := by rw [← Nat.mul_add]
              _ = (2 * W) * (2 * W) := by rw [h4]
          have h4 : (2 * W) * (2 * W) = 4 * W * W := by
            calc (2 * W) * (2 * W) = 2 * (W * (2 * W)) := Nat.mul_assoc 2 W (2 * W)
              _ = 2 * (2 * (W * W)) := by rw [Nat.mul_left_comm W 2 W]
              _ = (2 * 2) * (W * W) := (Nat.mul_assoc 2 2 (W * W)).symm
              _ = 4 * W * W := (Nat.mul_assoc 4 W W).symm
          have : (2 * W - d) * (2 * W + d) ≤ 4 * W * W := by omega
          exact this
        · let d := 9 * a - 2 * W
          have h1 : 9 * a = 2 * W + d := by omega
          have h2 : 4 * W - 9 * a = 2 * W - d := by omega
          rw [h2, h1]
          have h3 : (2 * W + d) * (2 * W - d) + d * d = (2 * W) * (2 * W) := by
            have h4 : (2 * W - d) + d = 2 * W := by omega
            calc (2 * W + d) * (2 * W - d) + d * d
                = (2 * W) * (2 * W - d) + d * (2 * W - d) + d * d := by rw [Nat.add_mul]
              _ = (2 * W) * (2 * W - d) + d * ((2 * W - d) + d) := by rw [Nat.add_assoc, ← Nat.mul_add]
              _ = (2 * W) * (2 * W - d) + d * (2 * W) := by rw [h4]
              _ = (2 * W) * (2 * W - d) + (2 * W) * d := by rw [Nat.mul_comm d]
              _ = (2 * W) * ((2 * W - d) + d) := by rw [← Nat.mul_add]
              _ = (2 * W) * (2 * W) := by rw [h4]
          have h4 : (2 * W) * (2 * W) = 4 * W * W := by
            calc (2 * W) * (2 * W) = 2 * (W * (2 * W)) := Nat.mul_assoc 2 W (2 * W)
              _ = 2 * (2 * (W * W)) := by rw [Nat.mul_left_comm W 2 W]
              _ = (2 * 2) * (W * W) := (Nat.mul_assoc 2 2 (W * W)).symm
              _ = 4 * W * W := (Nat.mul_assoc 4 W W).symm
          have : (2 * W + d) * (2 * W - d) ≤ 4 * W * W := by omega
          exact this
      have hW_lt : 9 * ell * W ≤ 9 * ell * (9 * t) := Nat.mul_le_mul_left (9 * ell) (Nat.le_of_lt ht_gt_W)
      have hchain : 9 * ell * (9 * t) = 81 * (t * ell) := by
        calc 9 * ell * (9 * t) = 9 * (ell * (9 * t)) := Nat.mul_assoc 9 ell (9 * t)
          _ = 9 * (9 * (ell * t)) := by rw [Nat.mul_left_comm ell 9 t]
          _ = (9 * 9) * (t * ell) := by rw [← Nat.mul_assoc 9 9, Nat.mul_comm ell t]
          _ = 81 * (t * ell) := rfl
      have hup : 81 * (t * ell) < 9 * a * (4 * W - 9 * a) := by
        have h1 : 9 * (t * ell) < a * (4 * W - 9 * a) := by omega
        have h2 := Nat.mul_lt_mul_of_pos_left h1 (by decide : 0 < 9)
        rw [← Nat.mul_assoc 9 9, ← Nat.mul_assoc 9 a] at h2
        exact h2
      have hfin : 9 * ell * W < 4 * W * W :=
        Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (hchain ▸ hW_lt) hup) hAMGM
      have hfin' : W * (9 * ell) < W * (4 * W) := by
        calc W * (9 * ell) = 9 * ell * W := Nat.mul_comm W (9 * ell)
          _ < 4 * W * W := hfin
          _ = W * (4 * W) := Nat.mul_comm (4 * W) W
      exact Nat.lt_of_mul_lt_mul_left hfin'
    -- Degree bounds in R: high > 5W - 9a, low > (5W + 9a)/3, both > m/3
    have hD_high : ∀ x : Fin n, high x = true → 5 * W < 9 * sumW w (Dx x) + 9 * a := fun x hx => by
      simp only [high, Bool.and_eq_true, Bool.not_eq_true'] at hx
      have hxpos : 0 < w x := by simp [O] at hx; exact hx.1.1
      have hBx0 : sumW w (Bx x) = 0 := (sumW_eq_zero_iff w (Bx x)).mpr (fun v hv => by
        classical simp [Bx] at hv; exact False.elim (by
          have : low x = true := by classical simp [low, hx.1]; exact ⟨v, hv.2⟩
          rw [hx.2] at this; cases this))
      have hpart_x : sumW w (Z x) + sumW w (Dx x) = wdeg G w x := by
        have hst2 : ∀ a1 a2 a3 s1 s2 s3 : Nat, s1 + s2 = s3 → a1 + a2 = a3 → (a1 + s1) + (a2 + s2) = a3 + s3 := by
          intro a1 a2 a3 s1 s2 s3 h1 h2; omega
        have aux : ∀ xs : List (Fin n),
            (xs.map (fun v => if Z x v then w v else 0)).sum +
            (xs.map (fun v => if Dx x v then w v else 0)).sum =
            (xs.map (fun v => if nbrB G x v then w v else 0)).sum := by
          intro xs; induction xs with | nil => simp | cons v r ih =>
            simp only [List.map_cons, List.sum_cons]
            refine hst2 _ _ _ _ _ _ ih ?_
            by_cases hwv : 0 < w v
            · by_cases hvQ : Q v = true
              · have hD : Dx x v = false := by simp [Dx, O, hvQ]
                cases ha : adjB G x v <;> simp [Z, setInter, nbrB, hvQ, hD, ha]
              · have hvO : O v = true := by simp [O, hwv, hvQ]
                have hZv : Z x v = false := by simp [Z, setInter, hvQ]
                cases ha : adjB G x v
                · have hD : Dx x v = false := by classical simp [Dx, RedEdge, (adjB_false_iff G _ _).mp ha]
                  simp [hZv, hD, nbrB, ha]
                · have hxv := (adjB_iff G _ _).mp ha
                  have hsh : ∃ q, Z x q = true ∧ Z v q = true := Classical.byContradiction (fun hno => by
                    have hbl : BlueEdge x v := ⟨hx.1, hvO, hxv, fun q hq => by cases h2 : Z v q; rfl; exact False.elim (hno ⟨q, hq, h2⟩)⟩
                    have : low x = true := by classical simp [low, hx.1]; exact ⟨v, hbl⟩
                    rw [hx.2] at this; cases this)
                  have hD : Dx x v = true := by classical simp [Dx, hvO, RedEdge, hx.1, hxv, hsh]
                  simp [hZv, hD, nbrB, ha]
            · have h0 : w v = 0 := by omega
              simp [h0]
        exact aux _
      have hZle : sumW w (Z x) ≤ a := sumW_le_of_sub w (fun q hq => by simp [Z, setInter] at hq; exact hq.1)
      have := hdeg_G x hxpos; omega
    have hD_low : ∀ x : Fin n, low x = true → 5 * W + 9 * a < 27 * sumW w (Dx x) := fun x hx => by
      classical simp [low] at hx
      obtain ⟨u, hbu⟩ := hx.2
      have h1 := hA3_single x hx.1
      have h2 := hdisj_Z x u hbu
      have h3 := ht_min (sumW w (Z u)) ⟨u, hbu.2.1, rfl⟩
      omega
    -- Extend R to maximal triangle-free J on O
    have hRO : ∀ u v, RedR u v → O u = true ∧ O v = true := fun u v h => ⟨h.1, h.2.1⟩
    obtain ⟨J, hJs, hJtf, hRJ, hJO, hJmax⟩ := exists_maximal_tf_ext RedR hRedR_s hRedR_tf O hRO
    let wO : Fin n → Nat := restrictW w O
    have hwO_pos_iff : ∀ v, 0 < wO v ↔ O v = true := fun v => by
      simp only [wO, restrictW, O]
      cases hvO : (decide (0 < w v) && !Q v)
      · simp
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hvO; simp [hvO.1]
    have htotO : totalW wO = m := rfl
    have hdeg_J_all : ∀ v, 0 < wO v → m < 3 * wdeg J wO v := fun v hv => by
      have hvO := (hwO_pos_iff v).mp hv
      have hD_le : sumW w (Dx v) ≤ wdeg J wO v := by
        unfold wdeg; rw [sumW_restrictW]
        exact sumW_le_of_sub w (fun u hu => by
          classical simp [Dx] at hu
          simp [setInter, nbrB, hu.1, (adjB_iff J _ _).mpr (hRJ v u hu.2)])
      by_cases hl : low v = true
      · have := hD_low v hl; omega
      · have hh : high v = true := by simp [high, hvO, show low v = false by cases h : low v <;> simp_all]
        have := hD_high v hh; omega
    have hnbJ : ¬ ∃ A : BSet n,
        (∀ u v, 0 < wO u → 0 < wO v → A u = true → A v = true → ¬ J u v) ∧
        (∀ u v, 0 < wO u → 0 < wO v → A u = false → A v = false → ¬ J u v) :=
      fun ⟨A, h1, h2⟩ => hbip ⟨A,
        fun u v hu hv hAu hAv hR => h1 u v ((hwO_pos_iff u).mpr hu) ((hwO_pos_iff v).mpr hv) hAu hAv (hRJ u v hR),
        fun u v hu hv hAu hAv hR => h2 u v ((hwO_pos_iff u).mpr hu) ((hwO_pos_iff v).mpr hv) hAu hAv (hRJ u v hR)⟩
    have hJO' : ∀ u v, J u v → 0 < wO u ∧ 0 < wO v := fun u v h =>
      ⟨(hwO_pos_iff u).mpr (hJO u v h).1, (hwO_pos_iff v).mpr (hJO u v h).2⟩
    have hJmax' : ∀ u v, 0 < wO u → 0 < wO v → u ≠ v → ¬ J u v → ∃ z, 0 < wO z ∧ J u z ∧ J v z :=
      fun u v hu hv hne hn => by
        obtain ⟨z, hz, h1, h2⟩ := hJmax u v ((hwO_pos_iff u).mp hu) ((hwO_pos_iff v).mp hv) hne hn
        exact ⟨z, (hwO_pos_iff z).mpr hz, h1, h2⟩
    have hJdeg_high : ∀ v, high v = true → 5 * W < 9 * wdeg J wO v + 9 * a := fun v hv => by
      have hD_le : sumW w (Dx v) ≤ wdeg J wO v := by
        unfold wdeg; rw [sumW_restrictW]
        exact sumW_le_of_sub w (fun u hu => by classical simp [Dx] at hu; simp [setInter, nbrB, hu.1, (adjB_iff J _ _).mpr (hRJ v u hu.2)])
      have := hD_high v hv; omega
    have hJdeg_low : ∀ v, low v = true → 5 * W + 9 * a < 27 * wdeg J wO v := fun v hv => by
      have hD_le : sumW w (Dx v) ≤ wdeg J wO v := by
        unfold wdeg; rw [sumW_restrictW]
        exact sumW_le_of_sub w (fun u hu => by classical simp [Dx] at hu; simp [setInter, nbrB, hu.1, (adjB_iff J _ _).mpr (hRJ v u hu.2)])
      have := hD_low v hv; omega
    have hJdeg_any_lo : 18 * a < 5 * W → ∀ v, O v = true → 5 * W + 9 * a < 27 * wdeg J wO v := fun hlt v hv => by
      by_cases hl : low v = true
      · exact hJdeg_low v hl
      · have hh : high v = true := by simp [high, hv, show low v = false by cases h : low v <;> simp_all]
        have := hJdeg_high v hh; omega
    have hJdeg_any_hi : 5 * W ≤ 18 * a → ∀ v, O v = true → 5 * W < 9 * wdeg J wO v + 9 * a := fun hge v hv => by
      by_cases hl : low v = true
      · have := hJdeg_low v hl; omega
      · have hh : high v = true := by simp [high, hv, show low v = false by cases h : low v <;> simp_all]
        exact hJdeg_high v hh
    -- 5-cycle in J
    obtain ⟨c0, c1, c2, c3, c4, hc0, hc1, hc2, hc3, hc4, e01, e12, e23, e34, e40⟩ :=
      exists_five_cycle_of_nonbip J hJs hJtf wO hJO' hdeg_J_all hnbJ
    -- Case split on a: (1) 18*a < 5*W, (2) 5*W <= 18*a and 81*a <= 23*W, (3) 23*W < 81*a
    have hlist_split : 18 * a < 5 * W ∨ (5 * W ≤ 18 * a ∧ 81 * a ≤ 23 * W) ∨ 23 * W < 81 * a := by omega
    rcases hlist_split with hr1 | ⟨hr2a, hr2b⟩ | hr3
    · -- Range 2 < a < 5/2 using tf_list_lemma
      obtain ⟨k, L, hk1, hlen, hLpos, _, _, hfull, hsum_le, hmaxk⟩ :=
        tf_list_lemma J hJs hJtf wO (by omega) hJO' hJmax' hdeg_J_all
      have hk_ge2 : 2 ≤ k := hmaxk 2 [c0, c1, c2, c3, c4] (by omega) rfl
        (fun i => by match i with | ⟨0,_⟩ => exact hc0 | ⟨1,_⟩ => exact hc1 | ⟨2,_⟩ => exact hc2 | ⟨3,_⟩ => exact hc3 | ⟨4,_⟩ => exact hc4)
        (fun A hA => by
          have n01 : ¬ (A 0 = true ∧ A 1 = true) := fun ⟨a0, a1⟩ => hA 0 1 a0 a1 e01
          have n12 : ¬ (A 1 = true ∧ A 2 = true) := fun ⟨a1, a2⟩ => hA 1 2 a1 a2 e12
          have n23 : ¬ (A 2 = true ∧ A 3 = true) := fun ⟨a2, a3⟩ => hA 2 3 a2 a3 e23
          have n34 : ¬ (A 3 = true ∧ A 4 = true) := fun ⟨a3, a4⟩ => hA 3 4 a3 a4 e34
          have n40 : ¬ (A 4 = true ∧ A 0 = true) := fun ⟨a4, a0⟩ => hA 4 0 a4 a0 e40
          unfold cardB sumW
          change (if A 0 then 1 else 0) + ((if A 1 then 1 else 0) + ((if A 2 then 1 else 0) +
            ((if A 3 then 1 else 0) + ((if A 4 then 1 else 0) + 0)))) ≤ 2
          have hbool5 : ∀ (b0 b1 b2 b3 b4 : Bool),
              !(b0 && b1) = true → !(b1 && b2) = true → !(b2 && b3) = true →
              !(b3 && b4) = true → !(b4 && b0) = true →
              (if b0 then 1 else 0) + ((if b1 then 1 else 0) + ((if b2 then 1 else 0) +
                ((if b3 then 1 else 0) + ((if b4 then 1 else 0) + 0)))) ≤ 2 := by decide
          exact hbool5 (A 0) (A 1) (A 2) (A 3) (A 4)
            (by cases h0 : A 0 <;> cases h1 : A 1 <;> simp; exact n01 ⟨h0, h1⟩)
            (by cases h1 : A 1 <;> cases h2 : A 2 <;> simp; exact n12 ⟨h1, h2⟩)
            (by cases h2 : A 2 <;> cases h3 : A 3 <;> simp; exact n23 ⟨h2, h3⟩)
            (by cases h3 : A 3 <;> cases h4 : A 4 <;> simp; exact n34 ⟨h3, h4⟩)
            (by cases h4 : A 4 <;> cases h0 : A 0 <;> simp; exact n40 ⟨h4, h0⟩))
      let h := L.length
      have hh_ge5 : 5 ≤ h := by omega
      have h3k_eq : 3 * k = h + 1 := by omega
      let Y (i : Fin h) : BSet n := by
        classical exact fun v => high v && decide (∀ u, J v u ↔ J (L.get i) u)
      let b := sumW wO (fun v => decide (0 < wO v) && !decide (posSeen J L v = k))
      have hY_ind_bd : ∀ i : Fin h, NonemptyB (Y i) →
          3 * sumW w (Y i) + 5 * W < 9 * wdeg J wO (L.get i) + 9 * a ∧ sumW w (Y i) ≤ a := fun i ⟨y0, hy0⟩ => by
        classical simp only [Y, Bool.and_eq_true, decide_eq_true_eq] at hy0
        let X : BSet n := fun v => O v && !adjB J (L.get i) v
        have hnoE : NoEdgeBetween G X (Y i) := fun x y hx hy hxy => by
          classical simp only [Y, Bool.and_eq_true, decide_eq_true_eq] at hy
          simp only [X, Bool.and_eq_true, Bool.not_eq_true'] at hx
          have hyO : O y = true := by simp [high] at hy; exact hy.1.1
          have hR : RedR y x := by
            by_cases hsh : ∃ q, Z y q = true ∧ Z x q = true
            · exact ⟨hyO, hx.1, hs.2 _ _ hxy, hsh⟩
            · exfalso
              have hl : low y = true := by
                classical simp [low, hyO]; exact ⟨x, hyO, hx.1, hs.2 _ _ hxy, fun q hq => by cases h2 : Z x q; rfl; exact False.elim (hsh ⟨q, hq, h2⟩)⟩
              simp [high, hl] at hy
          have hJyx : J y x := hRJ y x hR
          have hJix : J (L.get i) x := (hy.2 x).mp hJyx
          exact ((adjB_false_iff J _ _).mp hx.2) hJix
        have hYind : IsIndep G (Y i) := fun x y hx hy hxy => by
          classical simp only [Y, Bool.and_eq_true, decide_eq_true_eq] at hx hy
          have hJxy : J x y := hRJ x y (by
            have hxO : O x = true := by simp [high] at hx; exact hx.1.1
            have hyO : O y = true := by simp [high] at hy; exact hy.1.1
            by_cases hsh : ∃ q, Z x q = true ∧ Z y q = true
            · exact ⟨hxO, hyO, hxy, hsh⟩
            · exfalso
              have hl : low x = true := by
                classical simp [low, hxO]; exact ⟨y, hxO, hyO, hxy, fun q hq => by cases h2 : Z y q; rfl; exact False.elim (hsh ⟨q, hq, h2⟩)⟩
              simp [high, hl] at hx)
          exact hJs.1 y ((hy.2 y).mpr ((hx.2 y).mp hJxy))
        have hy0X : X y0 = true := by
          simp only [X, Bool.and_eq_true, Bool.not_eq_true']
          refine ⟨by simp [high] at hy0; exact hy0.1.1, (adjB_false_iff J _ _).mpr (fun h => hJs.1 y0 ((hy0.2 y0).mpr h))⟩
        have hst := hstrict X (Y i) ⟨
          fun v hv => by simp [X, O] at hv; exact hv.1.1,
          fun v hv => by classical simp [Y, high, O] at hv; exact hv.1.1.1,
          ⟨y0, hy0X⟩, ⟨y0, by classical simp [Y, hy0]⟩, hnoE⟩
        have hXeq : sumW w X + wdeg J wO (L.get i) = m := by
          unfold wdeg; rw [sumW_restrictW]
          have aux : ∀ xs : List (Fin n),
              (xs.map (fun v => if X v then w v else 0)).sum +
              (xs.map (fun v => if setInter O (nbrB J (L.get i)) v then w v else 0)).sum =
              (xs.map (fun v => if O v then w v else 0)).sum := by
            intro xs; induction xs with | nil => simp | cons v r ih =>
              simp only [List.map_cons, List.sum_cons]
              cases hO : O v <;> cases ha : adjB J (L.get i) v
              · simp only [X, setInter, nbrB, hO, ha, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact ih
              · simp only [X, setInter, nbrB, hO, ha, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact ih
              · simp only [X, setInter, nbrB, hO, ha, Bool.true_and, Bool.not_false, Bool.false_eq_true, ↓reduceIte]; dsimp only [X, setInter, nbrB] at ih; omega
              · simp only [X, setInter, nbrB, hO, ha, Bool.true_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; dsimp only [X, setInter, nbrB] at ih; omega
          exact aux _
        have hYle : sumW w (Y i) ≤ a := hQmax (Y i) (fun v hv => by classical simp [Y, high, O] at hv; exact hv.1.1.1) hYind
        exact ⟨by omega, hYle⟩
      -- Count p := # {i : NonemptyB (Y i)}
      let pset : BSet h := by classical exact fun i => decide (NonemptyB (Y i))
      let p := cardB pset
      have hfull_cov : m ≤ ell + b + ((List.finRange h).map (fun i => sumW w (Y i))).sum := by
        have hsum_full : sumW w (fun v => high v && decide (posSeen J L v = k)) ≤
            ((List.finRange h).map (fun i => sumW w (Y i))).sum := by
          have hpt : ∀ v, (if high v && decide (posSeen J L v = k) then w v else 0) ≤
              ((List.finRange h).map (fun i => if Y i v then w v else 0)).sum := fun v => by
            cases hf : (high v && decide (posSeen J L v = k))
            · simp
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
              have hvO : O v = true := by simp [high] at hf; exact hf.1.1
              obtain ⟨i, hi⟩ := hfull v ((hwO_pos_iff v).mpr hvO) hf.2
              have hYv : Y i v = true := by classical simp [Y, hf.1, hi]
              have aux : ∀ xs : List (Fin h), i ∈ xs → w v ≤ (xs.map (fun j => if Y j v then w v else 0)).sum := by
                intro xs hm; induction xs with | nil => cases hm | cons a r ih =>
                  simp only [List.map_cons, List.sum_cons]
                  rcases List.mem_cons.mp hm with rfl | hr
                  · simp [hYv]
                  · have := ih hr; omega
              simpa [hf] using aux (List.finRange h) (List.mem_finRange i)
          unfold sumW
          have hdc : ((List.finRange h).map (fun i => ((List.finRange n).map (fun v => if Y i v then w v else 0)).sum)).sum =
              ((List.finRange n).map (fun v => ((List.finRange h).map (fun i => if Y i v then w v else 0)).sum)).sum :=
            list_double_count _ _ _
          rw [hdc]; exact list_sum_leR _ _ _ (fun v _ => hpt v)
        have hpart : sumW w (fun v => high v && decide (posSeen J L v = k)) +
            sumW w (fun v => high v && !decide (posSeen J L v = k)) = sumW w high := by
          have hst2 : ∀ a1 a2 a3 s1 s2 s3 : Nat, s1 + s2 = s3 → a1 + a2 = a3 → (a1 + s1) + (a2 + s2) = a3 + s3 := by
            intro a1 a2 a3 s1 s2 s3 h1 h2; omega
          have aux : ∀ xs : List (Fin n),
              (xs.map (fun v => if high v && decide (posSeen J L v = k) then w v else 0)).sum +
              (xs.map (fun v => if high v && !decide (posSeen J L v = k) then w v else 0)).sum =
              (xs.map (fun v => if high v then w v else 0)).sum := by
            intro xs; induction xs with | nil => simp | cons v r ih =>
              simp only [List.map_cons, List.sum_cons]
              refine hst2 _ _ _ _ _ _ ih ?_
              cases high v <;> cases decide (posSeen J L v = k) <;> simp
          exact aux _
        have hnf_le : sumW w (fun v => high v && !decide (posSeen J L v = k)) ≤ b := by
          unfold b; rw [sumW_restrictW]
          exact sumW_le_of_sub w (fun v hv => by
            simp only [Bool.and_eq_true] at hv
            have hvO : O v = true := by simp [high] at hv; exact hv.1.1
            simp [setInter, hvO, (hwO_pos_iff v).mpr hvO, hv.2])
        omega
      -- Master inequality: 9 * ell >= h * (18*a - 4*W) + p * (10*W - 36*a) + 18*b
      have hmaster : h * (18 * a - 4 * W) + p * (10 * W - 36 * a) + 18 * b ≤ 9 * ell := by
        have hper_Y : ∀ i : Fin h,
            9 * sumW w (Y i) + 15 * W ≤
            27 * wdeg J wO (L.get i) + 27 * a + (if pset i then 0 else 10 * W - 36 * a) := by
          intro i
          by_cases hne : NonemptyB (Y i)
          · have hpi : pset i = true := by classical simp [pset, hne]
            have h1 := (hY_ind_bd i hne).1
            rw [hpi]; simp only [↓reduceIte, Nat.add_zero]; omega
          · have hpi : pset i = false := by classical simp [pset, hne]
            have h0 : sumW w (Y i) = 0 := (sumW_eq_zero_iff w (Y i)).mpr (fun v hv => False.elim (hne ⟨v, hv⟩))
            have hdg := hJdeg_any_lo hr1 (L.get i) ((hwO_pos_iff _).mp (hLpos i))
            rw [h0, hpi]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.zero_add]; omega
        have hsum_Y := list_sum_leR (List.finRange h)
          (fun i => 9 * sumW w (Y i) + 15 * W)
          (fun i => 27 * wdeg J wO (L.get i) + 27 * a + (if pset i then 0 else 10 * W - 36 * a))
          (fun i _ => hper_Y i)
        have hLsum : ((List.finRange h).map (fun i => wdeg J wO (L.get i))).sum = (L.map (fun u => wdeg J wO u)).sum := by
          have hmap : L = (List.finRange h).map (fun i => L.get i) := by
            apply List.ext_getElem
            · simp [h]
            · intro j h1 h2; simp [List.getElem_map, List.getElem_finRange]
          exact ((congrArg (fun xs => (xs.map (fun u => wdeg J wO u)).sum) hmap).trans (by rw [List.map_map])).symm
        have hc1 : ((List.finRange h).map (fun _ => 15 * W)).sum = h * (15 * W) := by
          have a' : ∀ l : List (Fin h), (l.map (fun _ => 15 * W)).sum = l.length * (15 * W) := by
            intro l; induction l with | nil => simp | cons _ r ih =>
              simp only [List.map_cons, List.sum_cons, List.length_cons]
              rw [Nat.succ_mul r.length (15 * W), ih, Nat.add_comm]
          rw [a', List.length_finRange]
        have hc2 : ((List.finRange h).map (fun _ => 27 * a)).sum = h * (27 * a) := by
          have a' : ∀ l : List (Fin h), (l.map (fun _ => 27 * a)).sum = l.length * (27 * a) := by
            intro l; induction l with | nil => simp | cons _ r ih =>
              simp only [List.map_cons, List.sum_cons, List.length_cons]
              rw [Nat.succ_mul r.length (27 * a), ih, Nat.add_comm]
          rw [a', List.length_finRange]
        have hp_le_h : p ≤ h := by
          have hle := sumW_le_total (fun (_ : Fin h) => 1) pset
          change p ≤ totalW (fun (_ : Fin h) => 1) at hle
          have htot : totalW (fun (_ : Fin h) => 1) = h := by
            unfold totalW
            have a' : ∀ l : List (Fin h), (l.map (fun _ => (1 : Nat))).sum = l.length := by
              intro l; induction l with | nil => simp | cons _ r ihr => simp only [List.map_cons, List.sum_cons, List.length_cons, ihr]; exact Nat.add_comm 1 r.length
            rw [a', List.length_finRange]
          omega
        have h2 : ((List.finRange h).map (fun i => if pset i then 0 else 10 * W - 36 * a)).sum = (h - p) * (10 * W - 36 * a) := by
          have aux : ∀ (C : Nat) (xs : List (Fin h)),
              (xs.map (fun i => if pset i then 0 else C)).sum +
              (xs.map (fun i => if pset i then 1 else 0)).sum * C =
              xs.length * C := by
            intro C xs; induction xs with | nil => simp | cons x r ih =>
              simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.succ_mul]
              cases pset x
              · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.zero_add]
                calc (C + (r.map (fun i => if pset i then 0 else C)).sum) + (r.map (fun i => if pset i then 1 else 0)).sum * C
                    = ((r.map (fun i => if pset i then 0 else C)).sum + (r.map (fun i => if pset i then 1 else 0)).sum * C) + C := by omega
                  _ = r.length * C + C := by rw [ih]
              · simp only [↓reduceIte, Nat.one_mul, Nat.zero_add]
                calc (r.map (fun i => if pset i then 0 else C)).sum + (C + (r.map (fun i => if pset i then 1 else 0)).sum * C)
                    = ((r.map (fun i => if pset i then 0 else C)).sum + (r.map (fun i => if pset i then 1 else 0)).sum * C) + C := by omega
                  _ = r.length * C + C := by rw [ih]
          have h' := aux (10 * W - 36 * a) (List.finRange h); rw [List.length_finRange] at h'
          have hsub_eq : (h - p) * (10 * W - 36 * a) + p * (10 * W - 36 * a) = h * (10 * W - 36 * a) := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hp_le_h]
          have hp_def : ((List.finRange h).map (fun i => if pset i then 1 else 0)).sum = p := rfl
          rw [hp_def] at h'
          exact Nat.add_right_cancel (h'.trans hsub_eq.symm)
        rw [laddR, laddR, laddR, lmulR (List.finRange h) 9, lmulR (List.finRange h) 27, hc1, hc2, h2, hLsum] at hsum_Y
        have h27 : 27 * (L.map (fun u => wdeg J wO u)).sum + 27 * b ≤ 27 * (k * m) := by
          have := Nat.mul_le_mul_left 27 hsum_le; rw [Nat.mul_add] at this; exact this
        have h27km : 27 * (k * m) + h * (9 * a) = 9 * m + h * (9 * W) := by
          have hstep : 27 * (k * m) = 9 * (3 * k) * m := by
            calc 27 * (k * m) = (9 * 3) * k * m := by rw [← Nat.mul_assoc]
              _ = 9 * (3 * k) * m := by rw [Nat.mul_assoc 9 3 k]
          rw [hstep, h3k_eq, Nat.mul_add, Nat.mul_one, Nat.add_mul]
          have h2 : 9 * h * (m + a) = 9 * h * W := by rw [hm_eq]
          rw [Nat.mul_add] at h2
          have hsw1 : 9 * h * W = h * (9 * W) := by rw [Nat.mul_assoc, Nat.mul_left_comm 9 h W]
          have hsw2 : 9 * h * a = h * (9 * a) := by rw [Nat.mul_assoc, Nat.mul_left_comm 9 h a]
          omega
        have h_mul_p : (h - p) * (10 * W - 36 * a) + p * (10 * W - 36 * a) = h * (10 * W - 36 * a) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hp_le_h]
        have h_X : h * (18 * a - 4 * W) + h * (10 * W - 36 * a) + h * (18 * a) = h * (6 * W) := by
          rw [← Nat.mul_add, ← Nat.mul_add]; congr 1; omega
        have h_15 : h * (15 * W) = h * (9 * W) + h * (6 * W) := by rw [← Nat.mul_add]; congr 1; omega
        have h_27 : h * (27 * a) = h * (18 * a) + h * (9 * a) := by rw [← Nat.mul_add]; congr 1; omega
        have hm_arith : ∀ (sY sL b' ell' m' km' tX1 tX2 pX2 t6W t9W t15W t9a t18a t27a : Nat),
            9 * sY + t15W ≤ 27 * sL + t27a + (tX2 - pX2) →
            pX2 ≤ tX2 →
            27 * sL + 27 * b' ≤ 27 * km' →
            27 * km' + t9a = 9 * m' + t9W →
            tX1 + tX2 + t18a = t6W →
            t15W = t9W + t6W →
            t27a = t18a + t9a →
            m' ≤ ell' + b' + sY →
            tX1 + pX2 + 18 * b' ≤ 9 * ell' := by
          intro sY sL b' ell' m' km' tX1 tX2 pX2 t6W t9W t15W t9a t18a t27a c1 c2 c3 c4 c5 c6 c7 c8
          have c8' : 9 * m' ≤ 9 * ell' + 9 * b' + 9 * sY := by omega
          omega
        have hpX2_eq : (h - p) * (10 * W - 36 * a) = h * (10 * W - 36 * a) - p * (10 * W - 36 * a) := by omega
        exact hm_arith ((List.finRange h).map (fun i => sumW w (Y i))).sum
          (L.map (fun u => wdeg J wO u)).sum b ell m (k * m)
          (h * (18 * a - 4 * W)) (h * (10 * W - 36 * a)) (p * (10 * W - 36 * a))
          (h * (6 * W)) (h * (9 * W)) (h * (15 * W)) (h * (9 * a)) (h * (18 * a)) (h * (27 * a))
          (by rw [hpX2_eq] at hsum_Y; exact hsum_Y) (by omega) h27 h27km h_X h_15 h_27 hfull_cov
      have h5_sub : 5 * (18 * a - 4 * W) + 20 * W = 90 * a := by
        have : 18 * a - 4 * W + 4 * W = 18 * a := by omega
        omega
      by_cases hp2 : 2 ≤ p
      · have h5 : 5 * (18 * a - 4 * W) ≤ h * (18 * a - 4 * W) := Nat.mul_le_mul_right _ hh_ge5
        have h2p : 2 * (10 * W - 36 * a) ≤ p * (10 * W - 36 * a) := Nat.mul_le_mul_right _ hp2
        omega
      · by_cases hp0 : p = 0
        · have hall0 : ((List.finRange h).map (fun i => sumW w (Y i))).sum = 0 := by
            have aux : ∀ xs : List (Fin h), (xs.map (fun i => if pset i then 1 else 0)).sum = 0 →
                (xs.map (fun i => sumW w (Y i))).sum = 0 := by
              intro xs hz; induction xs with | nil => simp | cons x r ih =>
                simp only [List.map_cons, List.sum_cons] at hz ⊢
                cases hx : pset x
                · have hne : ¬ NonemptyB (Y x) := by classical simp [pset] at hx; exact hx
                  have h0 := (sumW_eq_zero_iff w (Y x)).mpr (fun v hv => False.elim (hne ⟨v, hv⟩))
                  rw [h0, Nat.zero_add]; simp [hx] at hz; exact ih hz
                · simp [hx] at hz
            exact aux (List.finRange h) hp0
          have h5 : 5 * (18 * a - 4 * W) ≤ h * (18 * a - 4 * W) := Nat.mul_le_mul_right _ hh_ge5
          omega
        · have hp1 : p = 1 := by omega
          have hsum_le_a : ((List.finRange h).map (fun i => sumW w (Y i))).sum ≤ a := by
            have aux : ∀ xs : List (Fin h), (xs.map (fun i => if pset i then 1 else 0)).sum ≤ 1 →
                (xs.map (fun i => sumW w (Y i))).sum ≤ a := by
              intro xs hle1; induction xs with | nil => simp | cons x r ih =>
                simp only [List.map_cons, List.sum_cons] at hle1 ⊢
                cases hx : pset x
                · have hne : ¬ NonemptyB (Y x) := by classical simp [pset] at hx; exact hx
                  have h0 := (sumW_eq_zero_iff w (Y x)).mpr (fun v hv => False.elim (hne ⟨v, hv⟩))
                  rw [h0, Nat.zero_add]; simp [hx] at hle1; exact ih hle1
                · simp [hx] at hle1
                  have hne : NonemptyB (Y x) := by classical simp [pset] at hx; exact hx
                  have hrx0 : (r.map (fun i => sumW w (Y i))).sum = 0 := by
                    have a2 : ∀ l : List (Fin h), (l.map (fun i => if pset i then 1 else 0)).sum = 0 →
                        (l.map (fun i => sumW w (Y i))).sum = 0 := by
                      intro l hl; induction l with | nil => simp | cons u t iht =>
                        simp only [List.map_cons, List.sum_cons] at hl ⊢
                        cases hu : pset u
                        · have hn : ¬ NonemptyB (Y u) := by classical simp [pset] at hu; exact hu
                          rw [(sumW_eq_zero_iff w (Y u)).mpr (fun v hv => False.elim (hn ⟨v, hv⟩)), Nat.zero_add]; simp [hu] at hl; exact iht hl
                        · simp [hu] at hl
                    exact a2 r (by omega)
                  have := (hY_ind_bd x hne).2; omega
            exact aux (List.finRange h) (by change p ≤ 1; omega)
          have h5 : 5 * (18 * a - 4 * W) ≤ h * (18 * a - 4 * W) := Nat.mul_le_mul_right _ hh_ge5
          have hp1_le : 1 * (10 * W - 36 * a) = 10 * W - 36 * a := Nat.one_mul _
          rw [hp1, hp1_le] at hmaster
          omega
    · -- Range 5/2 <= a <= 23/9: no correction term!
      obtain ⟨k, L, hk1, hlen, hLpos, _, _, hfull, hsum_le, hmaxk⟩ :=
        tf_list_lemma J hJs hJtf wO (by omega) hJO' hJmax' hdeg_J_all
      have hk_ge2 : 2 ≤ k := hmaxk 2 [c0, c1, c2, c3, c4] (by omega) rfl
        (fun i => by match i with | ⟨0,_⟩ => exact hc0 | ⟨1,_⟩ => exact hc1 | ⟨2,_⟩ => exact hc2 | ⟨3,_⟩ => exact hc3 | ⟨4,_⟩ => exact hc4)
        (fun A hA => by
          have n01 : ¬ (A 0 = true ∧ A 1 = true) := fun ⟨a0, a1⟩ => hA 0 1 a0 a1 e01
          have n12 : ¬ (A 1 = true ∧ A 2 = true) := fun ⟨a1, a2⟩ => hA 1 2 a1 a2 e12
          have n23 : ¬ (A 2 = true ∧ A 3 = true) := fun ⟨a2, a3⟩ => hA 2 3 a2 a3 e23
          have n34 : ¬ (A 3 = true ∧ A 4 = true) := fun ⟨a3, a4⟩ => hA 3 4 a3 a4 e34
          have n40 : ¬ (A 4 = true ∧ A 0 = true) := fun ⟨a4, a0⟩ => hA 4 0 a4 a0 e40
          unfold cardB sumW
          change (if A 0 then 1 else 0) + ((if A 1 then 1 else 0) + ((if A 2 then 1 else 0) +
            ((if A 3 then 1 else 0) + ((if A 4 then 1 else 0) + 0)))) ≤ 2
          have hbool5 : ∀ (b0 b1 b2 b3 b4 : Bool),
              !(b0 && b1) = true → !(b1 && b2) = true → !(b2 && b3) = true →
              !(b3 && b4) = true → !(b4 && b0) = true →
              (if b0 then 1 else 0) + ((if b1 then 1 else 0) + ((if b2 then 1 else 0) +
                ((if b3 then 1 else 0) + ((if b4 then 1 else 0) + 0)))) ≤ 2 := by decide
          exact hbool5 (A 0) (A 1) (A 2) (A 3) (A 4)
            (by cases h0 : A 0 <;> cases h1 : A 1 <;> simp; exact n01 ⟨h0, h1⟩)
            (by cases h1 : A 1 <;> cases h2 : A 2 <;> simp; exact n12 ⟨h1, h2⟩)
            (by cases h2 : A 2 <;> cases h3 : A 3 <;> simp; exact n23 ⟨h2, h3⟩)
            (by cases h3 : A 3 <;> cases h4 : A 4 <;> simp; exact n34 ⟨h3, h4⟩)
            (by cases h4 : A 4 <;> cases h0 : A 0 <;> simp; exact n40 ⟨h4, h0⟩))
      let h := L.length
      have hh_ge5 : 5 ≤ h := by omega
      have h3k_eq : 3 * k = h + 1 := by omega
      let Y (i : Fin h) : BSet n := by
        classical exact fun v => high v && decide (∀ u, J v u ↔ J (L.get i) u)
      let b := sumW wO (fun v => decide (0 < wO v) && !decide (posSeen J L v = k))
      have hper_Y : ∀ i : Fin h, 9 * sumW w (Y i) + 15 * W ≤ 27 * wdeg J wO (L.get i) + 27 * a := fun i => by
        by_cases hne : NonemptyB (Y i)
        · obtain ⟨y0, hy0⟩ := hne
          classical simp only [Y, Bool.and_eq_true, decide_eq_true_eq] at hy0
          let X : BSet n := fun v => O v && !adjB J (L.get i) v
          have hnoE : NoEdgeBetween G X (Y i) := fun x y hx hy hxy => by
            classical simp only [Y, Bool.and_eq_true, decide_eq_true_eq] at hy
            simp only [X, Bool.and_eq_true, Bool.not_eq_true'] at hx
            have hyO : O y = true := by simp [high] at hy; exact hy.1.1
            have hR : RedR y x := by
              by_cases hsh : ∃ q, Z y q = true ∧ Z x q = true
              · exact ⟨hyO, hx.1, hs.2 _ _ hxy, hsh⟩
              · exfalso
                have hl : low y = true := by
                  classical simp [low, hyO]; exact ⟨x, hyO, hx.1, hs.2 _ _ hxy, fun q hq => by cases h2 : Z x q; rfl; exact False.elim (hsh ⟨q, hq, h2⟩)⟩
                simp [high, hl] at hy
            exact ((adjB_false_iff J _ _).mp hx.2) ((hy.2 x).mp (hRJ y x hR))
          have hy0X : X y0 = true := by
            simp only [X, Bool.and_eq_true, Bool.not_eq_true']
            refine ⟨by simp [high] at hy0; exact hy0.1.1, (adjB_false_iff J _ _).mpr (fun h => hJs.1 y0 ((hy0.2 y0).mpr h))⟩
          have hst := hstrict X (Y i) ⟨
            fun v hv => by simp [X, O] at hv; exact hv.1.1,
            fun v hv => by classical simp [Y, high, O] at hv; exact hv.1.1.1,
            ⟨y0, hy0X⟩, ⟨y0, by classical simp [Y, hy0]⟩, hnoE⟩
          have hXeq : sumW w X + wdeg J wO (L.get i) = m := by
            unfold wdeg; rw [sumW_restrictW]
            have aux : ∀ xs : List (Fin n),
                (xs.map (fun v => if X v then w v else 0)).sum +
                (xs.map (fun v => if setInter O (nbrB J (L.get i)) v then w v else 0)).sum =
                (xs.map (fun v => if O v then w v else 0)).sum := by
              intro xs; induction xs with | nil => simp | cons v r ih =>
                simp only [List.map_cons, List.sum_cons]
                cases hO : O v <;> cases ha : adjB J (L.get i) v
                · simp only [X, setInter, nbrB, hO, ha, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact ih
                · simp only [X, setInter, nbrB, hO, ha, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact ih
                · simp only [X, setInter, nbrB, hO, ha, Bool.true_and, Bool.not_false, Bool.false_eq_true, ↓reduceIte]; dsimp only [X, setInter, nbrB] at ih; omega
                · simp only [X, setInter, nbrB, hO, ha, Bool.true_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; dsimp only [X, setInter, nbrB] at ih; omega
            exact aux _
          omega
        · have h0 : sumW w (Y i) = 0 := (sumW_eq_zero_iff w (Y i)).mpr (fun v hv => False.elim (hne ⟨v, hv⟩))
          have hdg := hJdeg_any_hi hr2a (L.get i) ((hwO_pos_iff _).mp (hLpos i))
          rw [h0]; omega
      have hfull_cov : m ≤ ell + b + ((List.finRange h).map (fun i => sumW w (Y i))).sum := by
        have hsum_full : sumW w (fun v => high v && decide (posSeen J L v = k)) ≤
            ((List.finRange h).map (fun i => sumW w (Y i))).sum := by
          have hpt : ∀ v, (if high v && decide (posSeen J L v = k) then w v else 0) ≤
              ((List.finRange h).map (fun i => if Y i v then w v else 0)).sum := fun v => by
            cases hf : (high v && decide (posSeen J L v = k))
            · simp
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
              have hvO : O v = true := by simp [high] at hf; exact hf.1.1
              obtain ⟨i, hi⟩ := hfull v ((hwO_pos_iff v).mpr hvO) hf.2
              have hYv : Y i v = true := by classical simp [Y, hf.1, hi]
              have aux : ∀ xs : List (Fin h), i ∈ xs → w v ≤ (xs.map (fun j => if Y j v then w v else 0)).sum := by
                intro xs hm; induction xs with | nil => cases hm | cons a r ih =>
                  simp only [List.map_cons, List.sum_cons]
                  rcases List.mem_cons.mp hm with rfl | hr
                  · simp [hYv]
                  · have := ih hr; omega
              simpa [hf] using aux (List.finRange h) (List.mem_finRange i)
          unfold sumW
          rw [list_double_count (List.finRange h) (List.finRange n)]
          exact list_sum_leR _ _ _ (fun v _ => hpt v)
        have hpart : sumW w (fun v => high v && decide (posSeen J L v = k)) +
            sumW w (fun v => high v && !decide (posSeen J L v = k)) = sumW w high := by
          have hst2 : ∀ a1 a2 a3 s1 s2 s3 : Nat, s1 + s2 = s3 → a1 + a2 = a3 → (a1 + s1) + (a2 + s2) = a3 + s3 := by
            intro a1 a2 a3 s1 s2 s3 h1 h2; omega
          have aux : ∀ xs : List (Fin n),
              (xs.map (fun v => if high v && decide (posSeen J L v = k) then w v else 0)).sum +
              (xs.map (fun v => if high v && !decide (posSeen J L v = k) then w v else 0)).sum =
              (xs.map (fun v => if high v then w v else 0)).sum := by
            intro xs; induction xs with | nil => simp | cons v r ih =>
              simp only [List.map_cons, List.sum_cons]
              refine hst2 _ _ _ _ _ _ ih ?_
              cases high v <;> cases decide (posSeen J L v = k) <;> simp
          exact aux _
        have hnf_le : sumW w (fun v => high v && !decide (posSeen J L v = k)) ≤ b := by
          unfold b; rw [sumW_restrictW]
          exact sumW_le_of_sub w (fun v hv => by
            simp only [Bool.and_eq_true] at hv
            have hvO : O v = true := by simp [high] at hv; exact hv.1.1
            simp [setInter, hvO, (hwO_pos_iff v).mpr hvO, hv.2])
        omega
      have hsum_Y := list_sum_leR (List.finRange h)
        (fun i => 9 * sumW w (Y i) + 15 * W)
        (fun i => 27 * wdeg J wO (L.get i) + 27 * a) (fun i _ => hper_Y i)
      rw [laddR, laddR, lmulR (List.finRange h) 9, lmulR (List.finRange h) 27] at hsum_Y
      have hc1 : ((List.finRange h).map (fun _ => 15 * W)).sum = h * (15 * W) := by
        have a' : ∀ l : List (Fin h), (l.map (fun _ => 15 * W)).sum = l.length * (15 * W) := by
          intro l; induction l with | nil => simp | cons _ r ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            rw [Nat.succ_mul r.length (15 * W), ih, Nat.add_comm]
        rw [a', List.length_finRange]
      have hc2 : ((List.finRange h).map (fun _ => 27 * a)).sum = h * (27 * a) := by
        have a' : ∀ l : List (Fin h), (l.map (fun _ => 27 * a)).sum = l.length * (27 * a) := by
          intro l; induction l with | nil => simp | cons _ r ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            rw [Nat.succ_mul r.length (27 * a), ih, Nat.add_comm]
        rw [a', List.length_finRange]
      have hLsum : ((List.finRange h).map (fun i => wdeg J wO (L.get i))).sum = (L.map (fun u => wdeg J wO u)).sum := by
        have hmap : L = (List.finRange h).map (fun i => L.get i) := by
          apply List.ext_getElem
          · simp [h]
          · intro j h1 h2; simp [List.getElem_map, List.getElem_finRange]
        exact ((congrArg (fun xs => (xs.map (fun u => wdeg J wO u)).sum) hmap).trans (by rw [List.map_map])).symm
      rw [hc1, hc2, hLsum] at hsum_Y
      have h27km : 27 * (k * m) + h * (9 * a) = 9 * m + h * (9 * W) := by
        have h1 : 27 * (k * m) = 9 * (3 * k) * m := by
          calc 27 * (k * m) = (9 * 3) * k * m := by rw [← Nat.mul_assoc]
            _ = 9 * (3 * k) * m := by rw [Nat.mul_assoc 9 3 k]
        rw [h1, h3k_eq, Nat.mul_add, Nat.mul_one, Nat.add_mul]
        have h2 : 9 * h * (m + a) = 9 * h * W := by rw [hm_eq]
        rw [Nat.mul_add] at h2
        have h3 : 9 * h * a = h * (9 * a) := by rw [Nat.mul_assoc, Nat.mul_left_comm 9 h a]
        have h4 : 9 * h * W = h * (9 * W) := by rw [Nat.mul_assoc, Nat.mul_left_comm 9 h W]
        omega
      have h_mul : 5 * (6 * W - 18 * a) ≤ h * (6 * W - 18 * a) := Nat.mul_le_mul_right _ hh_ge5
      have h_eq : h * (6 * W - 18 * a) + h * (18 * a) = h * (6 * W) := by rw [← Nat.mul_add]; congr 1; omega
      have h_15 : h * (15 * W) = h * (9 * W) + h * (6 * W) := by rw [← Nat.mul_add]; congr 1; omega
      have h_27 : h * (27 * a) = h * (18 * a) + h * (9 * a) := by rw [← Nat.mul_add]; congr 1; omega
      have h27 : 27 * (L.map (fun u => wdeg J wO u)).sum + 27 * b ≤ 27 * (k * m) := by
        have := Nat.mul_le_mul_left 27 hsum_le; rw [Nat.mul_add] at this; exact this
      have harith : ∀ (ell' b' sY sL m' a' W' h' k' : Nat),
          m' ≤ ell' + b' + sY →
          9 * sY + h' * (15 * W') ≤ 27 * sL + h' * (27 * a') →
          27 * sL + 27 * b' ≤ 27 * (k' * m') →
          27 * (k' * m') + h' * (9 * a') = 9 * m' + h' * (9 * W') →
          5 * (6 * W' - 18 * a') ≤ h' * (6 * W' - 18 * a') →
          h' * (6 * W' - 18 * a') + h' * (18 * a') = h' * (6 * W') →
          h' * (15 * W') = h' * (9 * W') + h' * (6 * W') →
          h' * (27 * a') = h' * (18 * a') + h' * (9 * a') →
          9 * ell' < 4 * W' → 81 * a' ≤ 23 * W' → False := by
        intro ell' b' sY sL m' a' W' h' k' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; omega
      exact harith ell b ((List.finRange h).map (fun i => sumW w (Y i))).sum
        (L.map (fun u => wdeg J wO u)).sum m a W h k
        hfull_cov hsum_Y h27 h27km h_mul h_eq h_15 h_27 hell_lt hr2b
    · -- Range 23/9 < a < 3 (10-line proof from r3 Appendix A.6!)
      have hcls : ∃ x0 : Fin n, O x0 = true ∧
          3 * wdeg J wO x0 ≤ m + sumW wO (fun v => by classical exact O v && decide (∀ u, J v u ↔ J x0 u)) := by
        by_cases hlow0 : ∃ v : Fin n, O v = true ∧ 3 * wdeg J wO v ≤ m
        · obtain ⟨v, hvO, hdv⟩ := hlow0; exact ⟨v, hvO, by omega⟩
        · have hdeg' : ∀ v, 0 < wO v → m < 3 * wdeg J wO v := hdeg_J_all
          obtain ⟨k, L, hk1, hlen, hLpos, _, _, hfull, hsum_le, _⟩ :=
            tf_list_lemma J hJs hJtf wO (by omega) hJO' hJmax' hdeg'
          let T (i : Fin L.length) : BSet n := by
            classical exact fun v => O v && decide (∀ u, J v u ↔ J (L.get i) u)
          have hex_i : ∃ i : Fin L.length, 3 * wdeg J wO (L.get i) ≤ m + sumW wO (T i) := by
            let Full : BSet n := fun v => decide (0 < wO v) && decide (posSeen J L v = k)
            let NonFull : BSet n := fun v => decide (0 < wO v) && !decide (posSeen J L v = k)
            have hpart : sumW wO Full + sumW wO NonFull = m := by
              have aux : ∀ xs : List (Fin n),
                  (xs.map (fun v => if Full v then wO v else 0)).sum +
                  (xs.map (fun v => if NonFull v then wO v else 0)).sum = (xs.map wO).sum := by
                intro xs; induction xs with | nil => simp | cons v r ih =>
                  simp only [List.map_cons, List.sum_cons]
                  by_cases hwv : 0 < wO v
                  · by_cases hf : posSeen J L v = k
                    · rw [show Full v = true by simp [Full, hwv, hf], show NonFull v = false by simp [NonFull, hwv, hf]]; simp; omega
                    · rw [show Full v = false by simp [Full, hwv, hf], show NonFull v = true by simp [NonFull, hwv, hf]]; simp; omega
                  · simp [show wO v = 0 by omega]; exact ih
              exact aux _
            have hfc : sumW wO Full ≤ ((List.finRange L.length).map (fun i => sumW wO (T i))).sum := by
              have hpt : ∀ v, (if Full v then wO v else 0) ≤
                  ((List.finRange L.length).map (fun i => if T i v then wO v else 0)).sum := fun v => by
                cases hf : Full v; · simp
                · simp only [Full, Bool.and_eq_true, decide_eq_true_eq] at hf
                  obtain ⟨i, hi⟩ := hfull v hf.1 hf.2
                  have hTv : T i v = true := by classical simp [T, (hwO_pos_iff v).mp hf.1, hi]
                  have aux : ∀ xs : List (Fin L.length), i ∈ xs → wO v ≤ (xs.map (fun j => if T j v then wO v else 0)).sum := by
                    intro xs hm; induction xs with | nil => cases hm | cons a r ih =>
                      simp only [List.map_cons, List.sum_cons]
                      rcases List.mem_cons.mp hm with rfl | hr
                      · simp [hTv]
                      · have := ih hr; omega
                  simpa [hf] using aux (List.finRange L.length) (List.mem_finRange i)
              unfold sumW; rw [list_double_count (List.finRange L.length) (List.finRange n)]
              exact list_sum_leR _ _ _ (fun v _ => hpt v)
            have hLsum : ((List.finRange L.length).map (fun i => wdeg J wO (L.get i))).sum = (L.map (fun u => wdeg J wO u)).sum := by
              have hmap : L = (List.finRange L.length).map (fun i => L.get i) := by
                apply List.ext_getElem
                · simp
                · intro j h1 h2; simp [List.getElem_map, List.getElem_finRange]
              exact ((congrArg (fun xs => (xs.map (fun u => wdeg J wO u)).sum) hmap).trans (by rw [List.map_map])).symm
            have h3 : ((List.finRange L.length).map (fun i => 3 * wdeg J wO (L.get i) - m)).sum + L.length * m =
                3 * ((List.finRange L.length).map (fun i => wdeg J wO (L.get i))).sum := by
              have aux : ∀ xs : List (Fin L.length),
                  (xs.map (fun i => 3 * wdeg J wO (L.get i) - m)).sum + xs.length * m =
                  3 * (xs.map (fun i => wdeg J wO (L.get i))).sum := by
                intro xs; induction xs with | nil => simp | cons a r ih =>
                  have ha := hdeg' (L.get a) (hLpos a)
                  have hstep : ∀ d' s1 s2 rm m' : Nat, m' < 3 * d' → s1 + rm = 3 * s2 →
                      (3 * d' - m') + s1 + (rm + m') = 3 * (d' + s2) := by
                    intro d' s1 s2 rm m' h1 h2; rw [Nat.mul_add]; omega
                  simp only [List.map_cons, List.sum_cons, List.length_cons]
                  rw [Nat.succ_mul r.length m]
                  exact hstep _ _ _ _ _ ha ih
              have := aux (List.finRange L.length); rwa [List.length_finRange] at this
            have h4 : L.length * m + m = 3 * k * m := by
              rw [hlen, ← Nat.succ_mul, show (3 * k - 1).succ = 3 * k by omega]
            have hkm : 3 * (k * m) = 3 * k * m := (Nat.mul_assoc 3 k m).symm
            have hle' : ((List.finRange L.length).map (fun i => 3 * wdeg J wO (L.get i) - m)).sum ≤
                ((List.finRange L.length).map (fun i => sumW wO (T i))).sum := by
              rw [hLsum] at h3; change _ + sumW wO NonFull ≤ k * m at hsum_le; omega
            apply Classical.byContradiction; intro hno
            have aux : ∀ xs : List (Fin L.length), xs ≠ [] →
                (∀ i ∈ xs, sumW wO (T i) < 3 * wdeg J wO (L.get i) - m) →
                (xs.map (fun i => sumW wO (T i))).sum < (xs.map (fun i => 3 * wdeg J wO (L.get i) - m)).sum := by
              intro xs hne hlt; induction xs with | nil => exact False.elim (hne rfl) | cons a r ih =>
                simp only [List.map_cons, List.sum_cons]
                have ha := hlt a List.mem_cons_self
                by_cases hr : r = []
                · subst hr; simp; exact ha
                · have := ih hr (fun i hi => hlt i (List.mem_cons_of_mem _ hi)); omega
            have hne : List.finRange L.length ≠ [] := by
              intro he; have h0 : L.length = 0 := by simpa [List.length_finRange] using congrArg List.length he
              omega
            have := aux (List.finRange L.length) hne (fun i _ => by
              by_cases hle : 3 * wdeg J wO (L.get i) ≤ m + sumW wO (T i)
              · exact False.elim (hno ⟨i, hle⟩)
              · omega)
            omega
          obtain ⟨i, hi⟩ := hex_i
          refine ⟨L.get i, (hwO_pos_iff _).mp (hLpos i), ?_⟩
          have heq : sumW wO (fun v => by classical exact O v && decide (∀ u, J v u ↔ J (L.get i) u)) = sumW wO (T i) := rfl
          rwa [heq]
      obtain ⟨x0, hx0O, hc_bd⟩ := hcls
      let T : BSet n := by classical exact fun v => O v && decide (∀ u, J v u ↔ J x0 u)
      let c := sumW wO T
      change 3 * wdeg J wO x0 ≤ m + c at hc_bd
      have hT_eq : ∀ x, T x = true → wdeg J wO x = wdeg J wO x0 := fun x hx => by
        classical simp only [T, Bool.and_eq_true, decide_eq_true_eq] at hx
        unfold wdeg; exact sumW_congr _ (fun u => by
          cases h1 : adjB J x u <;> cases h2 : adjB J x0 u
          · exact h1.trans h2.symm
          · exact False.elim (((adjB_false_iff J _ _).mp h1) ((hx.2 u).mpr ((adjB_iff J _ _).mp h2)))
          · exact False.elim (((adjB_false_iff J _ _).mp h2) ((hx.2 u).mp ((adjB_iff J _ _).mp h1)))
          · exact h1.trans h2.symm)
      have hx0T : T x0 = true := by classical simp [T, hx0O]
      -- Find a G-edge x y with x ∈ T and y ∈ O \ N_J(x0) (necessarily blue!)
      have hex_xy : ∃ x y : Fin n, T x = true ∧ O y = true ∧ ¬ J x0 y ∧ G x y := by
        apply Classical.byContradiction; intro hno
        let X : BSet n := fun v => O v && !adjB J x0 v
        have hXeq : sumW w X + wdeg J wO x0 = m := by
          unfold wdeg; rw [sumW_restrictW]
          have aux : ∀ xs : List (Fin n),
              (xs.map (fun v => if X v then w v else 0)).sum +
              (xs.map (fun v => if setInter O (nbrB J x0) v then w v else 0)).sum =
              (xs.map (fun v => if O v then w v else 0)).sum := by
            intro xs; induction xs with | nil => simp | cons v r ih =>
              simp only [List.map_cons, List.sum_cons]
              cases hO : O v <;> cases ha : adjB J x0 v
              · simp only [X, setInter, nbrB, hO, ha, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact ih
              · simp only [X, setInter, nbrB, hO, ha, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact ih
              · simp only [X, setInter, nbrB, hO, ha, Bool.true_and, Bool.not_false, Bool.false_eq_true, ↓reduceIte]; dsimp only [X, setInter, nbrB] at ih; omega
              · simp only [X, setInter, nbrB, hO, ha, Bool.true_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; dsimp only [X, setInter, nbrB] at ih; omega
          exact aux _
        have hTeq : sumW w T = c := by unfold c wO; rw [sumW_restrictW]; exact sumW_congr _ (fun v => by classical simp only [T, setInter]; cases O v <;> simp)
        have hst := hstrict X T ⟨
          fun v hv => by simp [X, O] at hv; exact hv.1.1,
          fun v hv => by classical simp [T, O] at hv; exact hv.1.1,
          ⟨x0, by simp [X, hx0O, (adjB_false_iff J _ _).mpr (hJs.1 x0)]⟩,
          ⟨x0, hx0T⟩,
          fun u v hu hv huv => by
            simp only [X, Bool.and_eq_true, Bool.not_eq_true'] at hu
            exact hno ⟨v, u, hv, hu.1, (adjB_false_iff J _ _).mp hu.2, hs.2 _ _ huv⟩⟩
        omega
      obtain ⟨x, y, hxT, hyO, hnx0y, hxy⟩ := hex_xy
      have hxO : O x = true := by classical simp [T] at hxT; exact hxT.1
      have hxb_eq : ∀ u, J x u ↔ J x0 u := by classical simp [T] at hxT; exact hxT.2
      have hblue : BlueEdge x y := ⟨hxO, hyO, hxy, fun q hq => by
        cases hq2 : Z y q
        · rfl
        · exfalso; exact hnx0y ((hxb_eq y).mp (hRJ x y ⟨hxO, hyO, hxy, q, hq, hq2⟩))⟩
      have hdx_eq : wdeg J wO x = wdeg J wO x0 := hT_eq x hxT
      have hTeq : sumW w T = c := by unfold c wO; rw [sumW_restrictW]; exact sumW_congr _ (fun v => by classical simp only [T, setInter]; cases O v <;> simp)
      by_cases hsameN : ∀ u, J x u ↔ J y u
      · -- Subcase N_J(x) = N_J(y): 2a - 3 < c < a - 1, contradiction!
        have hDx_sub : ∀ u, Dx x u = true → setInter O (nbrB J x) u = true := fun u hu => by
          classical simp [Dx] at hu; simp [setInter, nbrB, hu.1, (adjB_iff J _ _).mpr (hRJ x u hu.2)]
        have hDy_sub : ∀ u, Dx y u = true → setInter O (nbrB J x) u = true := fun u hu => by
          classical simp [Dx] at hu; simp [setInter, nbrB, hu.1, (adjB_iff J _ _).mpr ((hsameN u).mpr (hRJ y u hu.2))]
        have hI_le : sumW w (setInter (Dx x) (Dx y)) ≤ a :=
          hQmax _ (fun u hu => by classical simp [setInter, Dx, O] at hu; exact hu.1.1.1)
            (fun u v hu hv huv => by
              classical simp [setInter, Dx, RedEdge, O] at hu hv
              exact hK4 x y u v (by simp [O] at hxO; exact hxO.1) (by simp [O] at hyO; exact hyO.1)
                hu.1.1.1 hv.1.1.1 hxy hu.1.2.2.2.1 hv.1.2.2.2.1 hu.2.2.2.2.1 hv.2.2.2.2.1 huv)
        have hinc := sumW_union_add_inter w (Dx x) (Dx y)
        have hU_le : sumW w (setUnion (Dx x) (Dx y)) ≤ wdeg J wO x := by
          unfold wdeg; rw [sumW_restrictW]
          exact sumW_le_of_sub w (fun u hu => by simp [setUnion] at hu; rcases hu with h | h; exact hDx_sub u h; exact hDy_sub u h)
        have hbl_sum := hA3_blue x y hblue
        have hc_lo : 18 * a < 9 * c + 3 * W := by omega
        -- Find a J-edge outside N_J(x) (else N_J(x) and O \ N_J(x) bipartition J!)
        have hex_e : ∃ u v : Fin n, O u = true ∧ O v = true ∧ ¬ J x u ∧ ¬ J x v ∧ J u v := by
          apply Classical.byContradiction; intro hno
          refine hnbJ ⟨fun u => adjB J x u, fun u v hu hv hAu hAv huv => ?_, fun u v hu hv hAu hAv huv => ?_⟩
          · exact hJtf x u v ((adjB_iff J _ _).mp hAu) ((adjB_iff J _ _).mp hAv) huv
          · exact hno ⟨u, v, (hwO_pos_iff u).mp hu, (hwO_pos_iff v).mp hv,
              (adjB_false_iff J _ _).mp hAu, (adjB_false_iff J _ _).mp hAv, huv⟩
        obtain ⟨u, v, huO, hvO, hnxu, hnxv, huv⟩ := hex_e
        have hdisj_3 : c + wdeg J wO u + wdeg J wO v ≤ m := by
          unfold wdeg; rw [sumW_restrictW, sumW_restrictW]
          have h1 := sumW_union_disj wO (A := T) (B := setInter O (nbrB J u)) (fun z ⟨hzT, hzu⟩ => by
            classical simp [T] at hzT; simp [setInter, nbrB, adjB_iff] at hzu
            exact hnxu ((hxb_eq u).mpr ((hzT.2 u).mp (hJs.2 _ _ hzu.2))))
          have h2 := sumW_union_disj wO (A := setUnion T (setInter O (nbrB J u))) (B := setInter O (nbrB J v))
            (fun z ⟨hz1, hzv⟩ => by
              simp only [setUnion, Bool.or_eq_true] at hz1
              simp [setInter, nbrB, adjB_iff] at hzv
              rcases hz1 with hzT | hzu
              · classical simp [T] at hzT
                exact hnxv ((hxb_eq v).mpr ((hzT.2 v).mp (hJs.2 _ _ hzv.2)))
              · simp [setInter, nbrB, adjB_iff] at hzu
                exact hJtf u v z huv hzu.2 hzv.2)
          have hle := sumW_le_total wO (setUnion (setUnion T (setInter O (nbrB J u))) (setInter O (nbrB J v)))
          have heq1 : sumW wO (setInter O (nbrB J u)) = sumW w (setInter O (nbrB J u)) := by
            unfold wO; rw [sumW_restrictW]; exact sumW_congr _ (fun z => by cases hO : O z <;> simp [setInter, hO])
          have heq2 : sumW wO (setInter O (nbrB J v)) = sumW w (setInter O (nbrB J v)) := by
            unfold wO; rw [sumW_restrictW]; exact sumW_congr _ (fun z => by cases hO : O z <;> simp [setInter, hO])
          omega
        have h1 : sumW w (Dx u) ≤ wdeg J wO u := by
          unfold wdeg; rw [sumW_restrictW]; exact sumW_le_of_sub w (fun z hz => by classical simp [Dx] at hz; simp [setInter, nbrB, hz.1, (adjB_iff J _ _).mpr (hRJ u z hz.2)])
        have h2 : sumW w (Dx v) ≤ wdeg J wO v := by
          unfold wdeg; rw [sumW_restrictW]; exact sumW_le_of_sub w (fun z hz => by classical simp [Dx] at hz; simp [setInter, nbrB, hz.1, (adjB_iff J _ _).mpr (hRJ v z hz.2)])
        have hbu : 5 * W < 9 * wdeg J wO u + 9 * a := by
          by_cases hl : low u = true
          · have := hJdeg_low u hl; omega
          · exact hJdeg_high u (by simp [high, huO, show low u = false by cases h : low u; rfl; exact False.elim (hl h)])
        have hbv : 5 * W < 9 * wdeg J wO v + 9 * a := by
          by_cases hl : low v = true
          · have := hJdeg_low v hl; omega
          · exact hJdeg_high v (by simp [high, hvO, show low v = false by cases h : low v; rfl; exact False.elim (hl h)])
        omega
      · -- Subcase N_J(x) ≠ N_J(y): pick v ∈ N_J(y) \ N_J(x), instant contradiction!
        have hex_v : ∃ v : Fin n, J y v ∧ ¬ J x v := by
          apply Classical.byContradiction; intro hno
          have hsub : ∀ v, J y v → J x v := fun v h => Classical.byContradiction (fun hn => hno ⟨v, h, hn⟩)
          have hnyx : ¬ J y x := fun h => hnx0y ((hxb_eq y).mp (hJs.2 _ _ h))
          exact hsameN (fun u => (max_tf_nbr_eq_of_supp hJs hJtf hJO hJmax hyO hnyx hsub u).symm)
        obtain ⟨v, hyv, hnxv⟩ := hex_v
        have hvO : O v = true := (hJO y v hyv).2
        have hdisj_3 : c + wdeg J wO y + wdeg J wO v ≤ m := by
          unfold wdeg; rw [sumW_restrictW, sumW_restrictW]
          have h1 := sumW_union_disj wO (A := T) (B := setInter O (nbrB J y)) (fun z ⟨hzT, hzy⟩ => by
            classical simp [T] at hzT; simp [setInter, nbrB, adjB_iff] at hzy
            exact hnx0y ((hzT.2 y).mp (hJs.2 _ _ hzy.2)))
          have h2 := sumW_union_disj wO (A := setUnion T (setInter O (nbrB J y))) (B := setInter O (nbrB J v))
            (fun z ⟨hz1, hzv⟩ => by
              simp only [setUnion, Bool.or_eq_true] at hz1
              simp [setInter, nbrB, adjB_iff] at hzv
              rcases hz1 with hzT | hzy
              · classical simp [T] at hzT
                exact hnxv ((hxb_eq v).mpr ((hzT.2 v).mp (hJs.2 _ _ hzv.2)))
              · simp [setInter, nbrB, adjB_iff] at hzy
                exact hJtf y v z hyv hzy.2 hzv.2)
          have hle := sumW_le_total wO (setUnion (setUnion T (setInter O (nbrB J y))) (setInter O (nbrB J v)))
          have heq1 : sumW wO (setInter O (nbrB J y)) = sumW w (setInter O (nbrB J y)) := by
            unfold wO; rw [sumW_restrictW]; exact sumW_congr _ (fun z => by cases hO : O z <;> simp [setInter, hO])
          have heq2 : sumW wO (setInter O (nbrB J v)) = sumW w (setInter O (nbrB J v)) := by
            unfold wO; rw [sumW_restrictW]; exact sumW_congr _ (fun z => by cases hO : O z <;> simp [setInter, hO])
          omega
        have hdv : 5 * W < 9 * wdeg J wO v + 9 * a := by
          by_cases hl : low v = true
          · have := hJdeg_low v hl; omega
          · exact hJdeg_high v (by simp [high, hvO, show low v = false by cases h : low v; rfl; exact False.elim (hl h)])
        have hbl_xy : 2 * W + 12 * a < 9 * wdeg J wO x + 9 * wdeg J wO y := by
          have h1 : sumW w (Dx x) ≤ wdeg J wO x := by
            unfold wdeg; rw [sumW_restrictW]; exact sumW_le_of_sub w (fun z hz => by classical simp [Dx] at hz; simp [setInter, nbrB, hz.1, (adjB_iff J _ _).mpr (hRJ x z hz.2)])
          have h2 : sumW w (Dx y) ≤ wdeg J wO y := by
            unfold wdeg; rw [sumW_restrictW]; exact sumW_le_of_sub w (fun z hz => by classical simp [Dx] at hz; simp [setInter, nbrB, hz.1, (adjB_iff J _ _).mpr (hRJ y z hz.2)])
          have := hA3_blue x y hblue; omega
        have hdx_low : 5 * W + 9 * a < 27 * wdeg J wO x := hJdeg_low x (by classical simp [low, hxO]; exact ⟨y, hblue⟩)
        omega

end Rank3Section
end BrandtK5
