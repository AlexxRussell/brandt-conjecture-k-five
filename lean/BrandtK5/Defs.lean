module

/-! Core definitions for Brandt's conjecture at clique order 5: simple graphs on
    `Fin n`, clique-freeness, exact `Nat`-weighted subsets, double counting,
    Woodall's binding number bound `bind(G) <= 3`, and maximal independent /
    triangle-free extensions. Pure `Init`, zero external dependencies. -/
@[expose] public section
namespace BrandtK5

abbrev Rel (n : Nat) := Fin n → Fin n → Prop

def Simple {n : Nat} (G : Rel n) : Prop :=
  (∀ v, ¬ G v v) ∧ (∀ u v, G u v → G v u)

def TriangleFreeOn {n : Nat} (G : Rel n) (S : Fin n → Prop) : Prop :=
  ∀ a b c, S a → S b → S c → G a b → G a c → G b c → False

def TriangleFree {n : Nat} (G : Rel n) : Prop :=
  ∀ a b c, G a b → G a c → G b c → False

def K4FreeOn {n : Nat} (G : Rel n) (S : Fin n → Prop) : Prop :=
  ∀ a b c d, S a → S b → S c → S d →
    G a b → G a c → G a d → G b c → G b d → G c d → False

def K4Free {n : Nat} (G : Rel n) : Prop :=
  ∀ a b c d, G a b → G a c → G a d → G b c → G b d → G c d → False

def K5Free {n : Nat} (G : Rel n) : Prop :=
  ∀ a b c d e,
    G a b → G a c → G a d → G a e →
    G b c → G b d → G b e →
    G c d → G c e → G d e → False

def CliqueFree {n : Nat} (G : Rel n) (k : Nat) : Prop :=
  ∀ f : Fin k → Fin n, (∀ i j, i ≠ j → G (f i) (f j)) → False

theorem K4Free_of_CliqueFree4 {n : Nat} {G : Rel n} (hs : Simple G) (h : CliqueFree G 4) : K4Free G :=
  fun a b c d hab hac had hbc hbd hcd => by
    let f : Fin 4 → Fin n := fun i =>
      match i.val with
      | 0 => a | 1 => b | 2 => c | _ => d
    refine h f (fun i j hij => ?_)
    have hne : i.val ≠ j.val := fun he => hij (Fin.ext he)
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => exact False.elim (hne rfl)
    | ⟨0, _⟩, ⟨1, _⟩ => exact hab
    | ⟨0, _⟩, ⟨2, _⟩ => exact hac
    | ⟨0, _⟩, ⟨3, _⟩ => exact had
    | ⟨1, _⟩, ⟨0, _⟩ => exact hs.2 _ _ hab
    | ⟨1, _⟩, ⟨1, _⟩ => exact False.elim (hne rfl)
    | ⟨1, _⟩, ⟨2, _⟩ => exact hbc
    | ⟨1, _⟩, ⟨3, _⟩ => exact hbd
    | ⟨2, _⟩, ⟨0, _⟩ => exact hs.2 _ _ hac
    | ⟨2, _⟩, ⟨1, _⟩ => exact hs.2 _ _ hbc
    | ⟨2, _⟩, ⟨2, _⟩ => exact False.elim (hne rfl)
    | ⟨2, _⟩, ⟨3, _⟩ => exact hcd
    | ⟨3, _⟩, ⟨0, _⟩ => exact hs.2 _ _ had
    | ⟨3, _⟩, ⟨1, _⟩ => exact hs.2 _ _ hbd
    | ⟨3, _⟩, ⟨2, _⟩ => exact hs.2 _ _ hcd
    | ⟨3, _⟩, ⟨3, _⟩ => exact False.elim (hne rfl)

theorem cliqueFree4_of_K4Free {n : Nat} {G : Rel n} (h : K4Free G) : CliqueFree G 4 :=
  fun f hf =>
    h (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) (f ⟨2, by omega⟩) (f ⟨3, by omega⟩)
      (hf _ _ (by decide)) (hf _ _ (by decide)) (hf _ _ (by decide))
      (hf _ _ (by decide)) (hf _ _ (by decide)) (hf _ _ (by decide))

theorem K5Free_iff_CliqueFree5 {n : Nat} {G : Rel n} (hs : Simple G) :
    K5Free G ↔ CliqueFree G 5 := by
  constructor
  · intro h f hf
    exact h (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) (f ⟨2, by omega⟩) (f ⟨3, by omega⟩) (f ⟨4, by omega⟩)
      (hf _ _ (by decide)) (hf _ _ (by decide)) (hf _ _ (by decide)) (hf _ _ (by decide))
      (hf _ _ (by decide)) (hf _ _ (by decide)) (hf _ _ (by decide))
      (hf _ _ (by decide)) (hf _ _ (by decide)) (hf _ _ (by decide))
  · intro h a b c d e hab hac had hae hbc hbd hbe hcd hce hde
    let f : Fin 5 → Fin n := fun i =>
      match i.val with
      | 0 => a | 1 => b | 2 => c | 3 => d | _ => e
    refine h f (fun i j hij => ?_)
    have hne : i.val ≠ j.val := fun he => hij (Fin.ext he)
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => exact False.elim (hne rfl)
    | ⟨0, _⟩, ⟨1, _⟩ => exact hab
    | ⟨0, _⟩, ⟨2, _⟩ => exact hac
    | ⟨0, _⟩, ⟨3, _⟩ => exact had
    | ⟨0, _⟩, ⟨4, _⟩ => exact hae
    | ⟨1, _⟩, ⟨0, _⟩ => exact hs.2 _ _ hab
    | ⟨1, _⟩, ⟨1, _⟩ => exact False.elim (hne rfl)
    | ⟨1, _⟩, ⟨2, _⟩ => exact hbc
    | ⟨1, _⟩, ⟨3, _⟩ => exact hbd
    | ⟨1, _⟩, ⟨4, _⟩ => exact hbe
    | ⟨2, _⟩, ⟨0, _⟩ => exact hs.2 _ _ hac
    | ⟨2, _⟩, ⟨1, _⟩ => exact hs.2 _ _ hbc
    | ⟨2, _⟩, ⟨2, _⟩ => exact False.elim (hne rfl)
    | ⟨2, _⟩, ⟨3, _⟩ => exact hcd
    | ⟨2, _⟩, ⟨4, _⟩ => exact hce
    | ⟨3, _⟩, ⟨0, _⟩ => exact hs.2 _ _ had
    | ⟨3, _⟩, ⟨1, _⟩ => exact hs.2 _ _ hbd
    | ⟨3, _⟩, ⟨2, _⟩ => exact hs.2 _ _ hcd
    | ⟨3, _⟩, ⟨3, _⟩ => exact False.elim (hne rfl)
    | ⟨3, _⟩, ⟨4, _⟩ => exact hde
    | ⟨4, _⟩, ⟨0, _⟩ => exact hs.2 _ _ hae
    | ⟨4, _⟩, ⟨1, _⟩ => exact hs.2 _ _ hbe
    | ⟨4, _⟩, ⟨2, _⟩ => exact hs.2 _ _ hce
    | ⟨4, _⟩, ⟨3, _⟩ => exact hs.2 _ _ hde
    | ⟨4, _⟩, ⟨4, _⟩ => exact False.elim (hne rfl)

theorem K4Free_iff_CliqueFree4 {n : Nat} {G : Rel n} (hs : Simple G) :
    K4Free G ↔ CliqueFree G 4 :=
  ⟨cliqueFree4_of_K4Free, K4Free_of_CliqueFree4 hs⟩

/-! Boolean characteristic sets and exact `Nat` weights. -/

abbrev BSet (n : Nat) := Fin n → Bool

def emptyB (n : Nat) : BSet n := fun _ => false
def allB (n : Nat) : BSet n := fun _ => true
def singletonB {n : Nat} (u : Fin n) : BSet n := fun v => decide (v = u)
def setUnion {n : Nat} (A B : BSet n) : BSet n := fun v => A v || B v
def setInter {n : Nat} (A B : BSet n) : BSet n := fun v => A v && B v
def setDiff {n : Nat} (A B : BSet n) : BSet n := fun v => A v && !B v
def setCompl {n : Nat} (A : BSet n) : BSet n := fun v => !A v
def SubB {n : Nat} (A B : BSet n) : Prop := ∀ v, A v = true → B v = true
def NonemptyB {n : Nat} (A : BSet n) : Prop := ∃ v, A v = true

def sumW {n : Nat} (w : Fin n → Nat) (S : BSet n) : Nat :=
  ((List.finRange n).map (fun v => if S v then w v else 0)).sum

def totalW {n : Nat} (w : Fin n → Nat) : Nat :=
  ((List.finRange n).map w).sum

def cardB {n : Nat} (S : BSet n) : Nat :=
  sumW (fun _ => 1) S

def restrictW {n : Nat} (w : Fin n → Nat) (S : BSet n) : Fin n → Nat :=
  fun v => if S v then w v else 0

private theorem list_sum_map_le {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := h a List.mem_cons_self
    have hr := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

private theorem list_sum_map_congr {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x = g x) : (xs.map f).sum = (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons a r ih =>
    simp only [List.map_cons, List.sum_cons, h a List.mem_cons_self,
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem list_sum_map_add {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a r ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem list_sum_map_mul {α : Type} (xs : List α) (c : Nat) (f : α → Nat) :
    (xs.map (fun x => c * f x)).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a r ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

private theorem list_sum_map_zero {α : Type} (xs : List α) :
    (xs.map (fun _ => (0 : Nat))).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons _ r ih => simp [ih]

private theorem list_sum_map_const {α : Type} (xs : List α) (c : Nat) :
    (xs.map (fun _ => c)).sum = c * xs.length := by
  induction xs with
  | nil => simp
  | cons _ r ih => simp [ih, Nat.mul_succ]; omega

theorem sumW_congr {n : Nat} (w : Fin n → Nat) {A B : BSet n}
    (h : ∀ v, A v = B v) : sumW w A = sumW w B :=
  list_sum_map_congr _ _ _ (fun v _ => by rw [h v])

theorem sumW_congr_on_pos {n : Nat} (w : Fin n → Nat) {A B : BSet n}
    (h : ∀ v, 0 < w v → A v = B v) : sumW w A = sumW w B :=
  list_sum_map_congr _ _ _ (fun v _ => by
    by_cases hw : 0 < w v
    · rw [h v hw]
    · have : w v = 0 := by omega
      simp [this])

theorem sumW_le_of_sub {n : Nat} (w : Fin n → Nat) {A B : BSet n}
    (h : SubB A B) : sumW w A ≤ sumW w B :=
  list_sum_map_le _ _ _ (fun v _ => by
    cases ha : A v
    · simp
    · simp [h v ha])

theorem sumW_le_of_sub_pos {n : Nat} (w : Fin n → Nat) {A B : BSet n}
    (h : ∀ v, 0 < w v → A v = true → B v = true) : sumW w A ≤ sumW w B :=
  list_sum_map_le _ _ _ (fun v _ => by
    by_cases hw : 0 < w v
    · cases ha : A v
      · simp
      · simp [h v hw ha]
    · have : w v = 0 := by omega
      simp [this])

theorem sumW_empty {n : Nat} (w : Fin n → Nat) : sumW w (emptyB n) = 0 :=
  list_sum_map_zero _

theorem sumW_all {n : Nat} (w : Fin n → Nat) : sumW w (allB n) = totalW w :=
  list_sum_map_congr _ _ _ (fun _ _ => by simp [allB])

theorem sumW_singleton {n : Nat} (w : Fin n → Nat) (u : Fin n) :
    sumW w (singletonB u) = w u := by
  have aux : ∀ xs : List (Fin n), xs.Nodup →
      (xs.map (fun v => if v = u then w v else 0)).sum = if u ∈ xs then w u else 0 := by
    intro xs hnd
    induction xs with
    | nil => simp
    | cons a r ih =>
      rw [List.nodup_cons] at hnd
      have hr := ih hnd.2
      simp only [List.map_cons, List.sum_cons, hr]
      by_cases hau : a = u
      · subst hau; simp [hnd.1]
      · have hne : u ≠ a := fun e => hau e.symm
        simp [hau, hne]
  have h1 := aux (List.finRange n) (List.nodup_finRange n)
  have hmem : u ∈ List.finRange n := List.mem_finRange u
  rw [ite_eq_left hmem] at h1
  unfold sumW singletonB
  exact (list_sum_map_congr _ _ _ (fun v _ => by simp)).trans h1

theorem sumW_union_add_inter {n : Nat} (w : Fin n → Nat) (A B : BSet n) :
    sumW w (setUnion A B) + sumW w (setInter A B) = sumW w A + sumW w B := by
  unfold sumW setUnion setInter
  rw [← list_sum_map_add, ← list_sum_map_add]
  refine list_sum_map_congr _ _ _ (fun v _ => ?_)
  cases A v <;> cases B v <;> simp

theorem sumW_union_disj {n : Nat} (w : Fin n → Nat) {A B : BSet n}
    (h : ∀ v, ¬ (A v = true ∧ B v = true)) :
    sumW w (setUnion A B) = sumW w A + sumW w B := by
  have hi : sumW w (setInter A B) = 0 := by
    unfold sumW setInter
    refine (list_sum_map_congr (List.finRange n) _ (fun _ => 0) (fun v _ => ?_)).trans (list_sum_map_zero _)
    cases ha : A v <;> cases hb : B v
    · simp
    · simp
    · simp
    · exact False.elim (h v ⟨ha, hb⟩)
  have hu := sumW_union_add_inter w A B
  omega

theorem sumW_diff_add_inter {n : Nat} (w : Fin n → Nat) (A B : BSet n) :
    sumW w (setDiff A B) + sumW w (setInter A B) = sumW w A := by
  unfold sumW setDiff setInter
  rw [← list_sum_map_add]
  refine list_sum_map_congr _ _ _ (fun v _ => ?_)
  cases A v <;> cases B v <;> simp

theorem sumW_add_compl {n : Nat} (w : Fin n → Nat) (A : BSet n) :
    sumW w A + sumW w (setCompl A) = totalW w := by
  unfold sumW setCompl totalW
  rw [← list_sum_map_add]
  refine list_sum_map_congr _ _ _ (fun v _ => ?_)
  cases A v <;> simp

theorem sumW_le_total {n : Nat} (w : Fin n → Nat) (A : BSet n) :
    sumW w A ≤ totalW w := by
  have := sumW_add_compl w A; omega

theorem sumW_scale {n : Nat} (w : Fin n → Nat) (c : Nat) (A : BSet n) :
    sumW (fun v => c * w v) A = c * sumW w A := by
  unfold sumW
  rw [← list_sum_map_mul]
  refine list_sum_map_congr _ _ _ (fun v _ => ?_)
  cases A v <;> simp

theorem totalW_scale {n : Nat} (w : Fin n → Nat) (c : Nat) :
    totalW (fun v => c * w v) = c * totalW w := by
  unfold totalW; exact list_sum_map_mul _ _ _

theorem sumW_mono_w {n : Nat} {w1 w2 : Fin n → Nat} (h : ∀ v, w1 v ≤ w2 v) (A : BSet n) :
    sumW w1 A ≤ sumW w2 A :=
  list_sum_map_le _ _ _ (fun v _ => by cases A v <;> simp [h v])

theorem sumW_restrictW {n : Nat} (w : Fin n → Nat) (S A : BSet n) :
    sumW (restrictW w S) A = sumW w (setInter S A) := by
  unfold sumW restrictW setInter
  refine list_sum_map_congr _ _ _ (fun v _ => ?_)
  cases S v <;> cases A v <;> simp

theorem totalW_restrictW {n : Nat} (w : Fin n → Nat) (S : BSet n) :
    totalW (restrictW w S) = sumW w S := rfl

theorem sumW_filter_pos {n : Nat} (w : Fin n → Nat) (A : BSet n) :
    sumW w A = sumW w (fun v => A v && decide (0 < w v)) :=
  sumW_congr_on_pos w (fun v hv => by simp [hv])

theorem sumW_pos_of_mem {n : Nat} (w : Fin n → Nat) {A : BSet n} {v : Fin n}
    (hv : A v = true) (hw : 0 < w v) : 0 < sumW w A := by
  have hsub : SubB (singletonB v) A := fun u hu => by
    simp only [singletonB, decide_eq_true_eq] at hu; rw [hu]; exact hv
  have hle := sumW_le_of_sub w hsub
  rw [sumW_singleton] at hle
  omega

theorem exists_mem_pos_of_sumW_pos {n : Nat} (w : Fin n → Nat) {A : BSet n}
    (h : 0 < sumW w A) : ∃ v, A v = true ∧ 0 < w v := by
  apply Classical.byContradiction; intro hno
  have h0 : sumW w A = 0 := by
    unfold sumW
    refine (list_sum_map_congr (List.finRange n) _ (fun _ => 0) (fun v _ => ?_)).trans (list_sum_map_zero _)
    cases ha : A v
    · simp
    · simp; by_cases hw : 0 < w v
      · exact False.elim (hno ⟨v, ha, hw⟩)
      · omega
  omega

theorem sumW_eq_zero_iff {n : Nat} (w : Fin n → Nat) (A : BSet n) :
    sumW w A = 0 ↔ ∀ v, A v = true → w v = 0 := by
  constructor
  · intro h0 v hv
    by_cases hw : 0 < w v
    · have := sumW_pos_of_mem w hv hw; omega
    · omega
  · intro hall
    unfold sumW
    refine (list_sum_map_congr (List.finRange n) _ (fun _ => 0) (fun v _ => ?_)).trans (list_sum_map_zero _)
    cases ha : A v
    · simp
    · simp [hall v ha]

theorem list_double_count {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    (xs.map (fun x => (ys.map (fun y => f x y)).sum)).sum =
    (ys.map (fun y => (xs.map (fun x => f x y)).sum)).sum := by
  induction xs with
  | nil => simp [list_sum_map_zero]
  | cons a r ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [← list_sum_map_add]

theorem double_count_w {n : Nat} (w : Fin n → Nat) (A B : BSet n) (rel : Fin n → Fin n → Bool) :
    ((List.finRange n).map (fun u => if A u then w u * sumW w (fun v => B v && rel u v) else 0)).sum =
    ((List.finRange n).map (fun v => if B v then w v * sumW w (fun u => A u && rel u v) else 0)).sum := by
  let f : Fin n → Fin n → Nat := fun u v => if A u && B v && rel u v then w u * w v else 0
  have hL : ((List.finRange n).map (fun u => if A u then w u * sumW w (fun v => B v && rel u v) else 0)).sum =
      ((List.finRange n).map (fun u => ((List.finRange n).map (fun v => f u v)).sum)).sum := by
    refine list_sum_map_congr _ _ _ (fun u _ => ?_)
    cases hu : A u
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ((list_sum_map_congr (List.finRange n) (fun v => f u v) (fun _ => 0) (fun v _ => by simp [f, hu])).trans (list_sum_map_zero _)).symm
    · simp only [↓reduceIte, sumW, ← list_sum_map_mul]
      refine list_sum_map_congr _ _ _ (fun v _ => ?_)
      simp only [f, hu, Bool.true_and]
      by_cases hc : (B v && rel u v) = true <;> simp [hc]
  have hR : ((List.finRange n).map (fun v => if B v then w v * sumW w (fun u => A u && rel u v) else 0)).sum =
      ((List.finRange n).map (fun v => ((List.finRange n).map (fun u => f u v)).sum)).sum := by
    refine list_sum_map_congr _ _ _ (fun v _ => ?_)
    cases hv : B v
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ((list_sum_map_congr (List.finRange n) (fun u => f u v) (fun _ => 0) (fun u _ => by simp [f, hv])).trans (list_sum_map_zero _)).symm
    · simp only [↓reduceIte, sumW, ← list_sum_map_mul]
      refine list_sum_map_congr _ _ _ (fun u _ => ?_)
      simp only [f, hv, Bool.and_true]
      by_cases hc : (A u && rel u v) = true <;> simp [hc, Nat.mul_comm]
  rw [hL, hR]; exact list_double_count _ _ f

theorem sumW_const_bound {n : Nat} (w : Fin n → Nat) (A : BSet n) (f : Fin n → Nat) (c : Nat)
    (h : ∀ v, A v = true → 0 < w v → f v ≤ c) :
    ((List.finRange n).map (fun v => if A v then w v * f v else 0)).sum ≤ c * sumW w A := by
  unfold sumW
  rw [← list_sum_map_mul]
  refine list_sum_map_le _ _ _ (fun v _ => ?_)
  cases hv : A v
  · simp
  · by_cases hw : 0 < w v
    · simp only [↓reduceIte, Nat.mul_comm c (w v)]
      exact Nat.mul_le_mul_left (w v) (h v hv hw)
    · have : w v = 0 := by omega
      simp [this]

theorem sumW_const_lb {n : Nat} (w : Fin n → Nat) (A : BSet n) (f : Fin n → Nat) (c : Nat)
    (h : ∀ v, A v = true → 0 < w v → c ≤ f v) :
    c * sumW w A ≤ ((List.finRange n).map (fun v => if A v then w v * f v else 0)).sum := by
  unfold sumW
  rw [← list_sum_map_mul]
  refine list_sum_map_le _ _ _ (fun v _ => ?_)
  cases hv : A v
  · simp
  · by_cases hw : 0 < w v
    · simp only [↓reduceIte, Nat.mul_comm c (w v)]
      exact Nat.mul_le_mul_left (w v) (h v hv hw)
    · have : w v = 0 := by omega
      simp [this]

/-! Graph neighborhood helpers (classical boolean adjacency). -/

noncomputable section GraphHelpers

noncomputable def adjB {n : Nat} (G : Rel n) (u v : Fin n) : Bool := by
  classical exact decide (G u v)

theorem adjB_iff {n : Nat} (G : Rel n) (u v : Fin n) :
    adjB G u v = true ↔ G u v := by
  classical simp [adjB]

theorem adjB_false_iff {n : Nat} (G : Rel n) (u v : Fin n) :
    adjB G u v = false ↔ ¬ G u v := by
  classical simp [adjB]

noncomputable def nbrB {n : Nat} (G : Rel n) (u : Fin n) : BSet n :=
  fun v => adjB G u v

noncomputable def nbrsB {n : Nat} (G : Rel n) (X : BSet n) : BSet n :=
  fun v => (List.finRange n).any (fun x => X x && adjB G x v)

theorem mem_nbrsB_iff {n : Nat} (G : Rel n) (X : BSet n) (v : Fin n) :
    nbrsB G X v = true ↔ ∃ x, X x = true ∧ G x v := by
  simp only [nbrsB, List.any_eq_true, Bool.and_eq_true, adjB_iff]
  constructor
  · rintro ⟨x, _, hx, hxv⟩; exact ⟨x, hx, hxv⟩
  · rintro ⟨x, hx, hxv⟩; exact ⟨x, List.mem_finRange x, hx, hxv⟩

noncomputable def wdeg {n : Nat} (G : Rel n) (w : Fin n → Nat) (u : Fin n) : Nat :=
  sumW w (nbrB G u)

noncomputable def degIn {n : Nat} (G : Rel n) (w : Fin n → Nat) (S : BSet n) (u : Fin n) : Nat :=
  sumW w (setInter S (nbrB G u))

noncomputable def commonB {n : Nat} (G : Rel n) (u v : Fin n) : BSet n :=
  setInter (nbrB G u) (nbrB G v)

def IsIndep {n : Nat} (G : Rel n) (S : BSet n) : Prop :=
  ∀ u v, S u = true → S v = true → ¬ G u v

def NoEdgeBetween {n : Nat} (G : Rel n) (X Y : BSet n) : Prop :=
  ∀ x y, X x = true → Y y = true → ¬ G x y

def Eligible {n : Nat} (G : Rel n) (w : Fin n → Nat) (X Y : BSet n) : Prop :=
  (∀ v, X v = true → 0 < w v) ∧
  (∀ v, Y v = true → 0 < w v) ∧
  NonemptyB X ∧ NonemptyB Y ∧ NoEdgeBetween G X Y

def EligibleIndep {n : Nat} (G : Rel n) (w : Fin n → Nat) (X Y : BSet n) : Prop :=
  Eligible G w X Y ∧ IsIndep G Y

/-- Woodall's exact binding number bound `bind(G) <= 3`: there exists a nonempty
    `X` whose open neighborhood omits some vertex and satisfies `|N_G(X)| <= 3 |X|`. -/
def BindLeThree {n : Nat} (G : Rel n) : Prop :=
  ∃ X : BSet n, NonemptyB X ∧ (∃ y, ¬ ∃ x, X x = true ∧ G x y) ∧
    cardB (nbrsB G X) ≤ 3 * cardB X

/-- Complement cross-complete formulation `M_3(bar G) >= totalW w` with `Nat` weights. -/
def M3Ge {n : Nat} (G : Rel n) (w : Fin n → Nat) : Prop :=
  ∃ X Y : BSet n, Eligible G w X Y ∧ 3 * sumW w X + sumW w Y ≥ totalW w

theorem bindLeThree_of_M3Ge {n : Nat} {G : Rel n} (hm : M3Ge G (fun _ => 1)) :
    BindLeThree G := by
  obtain ⟨X, Y, ⟨_, _, hXne, ⟨y, hy⟩, hnoE⟩, hscore⟩ := hm
  refine ⟨X, hXne, ⟨y, fun ⟨x, hx, hxy⟩ => hnoE x y hx hy hxy⟩, ?_⟩
  have hsub : SubB Y (setCompl (nbrsB G X)) := fun z hz => by
    simp only [setCompl, Bool.not_eq_true']
    cases hh : nbrsB G X z
    · rfl
    · rcases (mem_nbrsB_iff G X z).mp hh with ⟨x, hx, hxz⟩
      exact False.elim (hnoE x z hx hz hxz)
  have hle := sumW_le_of_sub (fun _ => 1) hsub
  have hpart := sumW_add_compl (fun _ => 1) (nbrsB G X)
  unfold cardB totalW at *
  omega

theorem totalW_pos_of_pos {n : Nat} (hn : 0 < n) : 0 < totalW (fun (_ : Fin n) => 1) := by
  have h := sumW_pos_of_mem (fun (_ : Fin n) => 1) (A := allB n) (v := ⟨0, hn⟩) rfl (by omega)
  rwa [sumW_all] at h

/-- Existence of a maximizer of `f : α → Nat` over any finite list-covered space,
    specialized to `BSet n` via `exists_max_nat`. -/
theorem exists_max_nat (P : Nat → Prop) (M : Nat) (hex : ∃ x, P x) (hbd : ∀ x, P x → x ≤ M) :
    ∃ x, P x ∧ ∀ y, P y → y ≤ x := by
  have aux : ∀ k : Nat, (∃ x, P x ∧ M - x ≤ k) → ∃ x, P x ∧ ∀ y, P y → y ≤ x := by
    intro k
    induction k with
    | zero =>
      rintro ⟨x, hx, hle⟩
      exact ⟨x, hx, fun y hy => by have := hbd x hx; have := hbd y hy; omega⟩
    | succ k ih =>
      rintro ⟨x, hx, hle⟩
      by_cases hbetter : ∃ y, P y ∧ M - y ≤ k
      · exact ih hbetter
      · refine ⟨x, hx, fun y hy => ?_⟩
        by_cases hlt : x < y
        · exact False.elim (hbetter ⟨y, hy, by have := hbd y hy; omega⟩)
        · omega
  obtain ⟨x, hx⟩ := hex
  exact aux M ⟨x, hx, by omega⟩

theorem exists_min_nat (P : Nat → Prop) (hex : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → x ≤ y := by
  have aux : ∀ m : Nat, (∃ j, j ≤ m ∧ P j) → ∃ x, P x ∧ ∀ y, P y → x ≤ y := by
    intro m; induction m with
    | zero =>
      rintro ⟨j, hj, hP⟩
      exact ⟨0, Nat.eq_zero_of_le_zero hj ▸ hP, fun _ _ => Nat.zero_le _⟩
    | succ m ih =>
      rintro ⟨j, hj, hP⟩
      by_cases hsm : ∃ i, i ≤ m ∧ P i
      · exact ih hsm
      · refine ⟨m + 1, ?_, fun y hy => ?_⟩
        · have hj_eq : j = m + 1 := by
            by_cases hle : j ≤ m
            · exact False.elim (hsm ⟨j, hle, hP⟩)
            · omega
          exact hj_eq ▸ hP
        · by_cases hy' : y ≤ m
          · exact False.elim (hsm ⟨y, hy', hy⟩)
          · omega
  obtain ⟨k, hk⟩ := hex
  exact aux k ⟨k, Nat.le_refl k, hk⟩

/-- Every weighted graph has an independent set on positive-weight vertices
    achieving the maximum weight `a`, and every positive-weight vertex outside
    it has a neighbor in it. -/
theorem exists_max_indep_w {n : Nat} (G : Rel n) (hs : Simple G) (w : Fin n → Nat) :
    ∃ Q : BSet n, (∀ v, Q v = true → 0 < w v) ∧ IsIndep G Q ∧
      (∀ I : BSet n, (∀ v, I v = true → 0 < w v) → IsIndep G I → sumW w I ≤ sumW w Q) ∧
      (∀ x, 0 < w x → Q x = false → ∃ q, Q q = true ∧ G x q) := by
  let P : Nat → Prop := fun m =>
    ∃ Q : BSet n, (∀ v, Q v = true → 0 < w v) ∧ IsIndep G Q ∧ sumW w Q = m
  have hex : ∃ m, P m := ⟨0, emptyB n, fun _ h => by simp [emptyB] at h,
    fun _ _ h => by simp [emptyB] at h, sumW_empty w⟩
  have hbd : ∀ m, P m → m ≤ totalW w := by
    rintro m ⟨Q, _, _, rfl⟩; exact sumW_le_total w Q
  obtain ⟨a, ⟨Q, hQpos, hQind, hQa⟩, hmax⟩ := exists_max_nat P (totalW w) hex hbd
  refine ⟨Q, hQpos, hQind, fun I hIpos hIind => ?_, fun x hwx hQx => ?_⟩
  · rw [hQa]; exact hmax (sumW w I) ⟨I, hIpos, hIind, rfl⟩
  · apply Classical.byContradiction; intro hno
    let Q' : BSet n := setUnion Q (singletonB x)
    have hQ'pos : ∀ v, Q' v = true → 0 < w v := fun v hv => by
      simp only [Q', setUnion, singletonB, Bool.or_eq_true, decide_eq_true_eq] at hv
      rcases hv with h | h
      · exact hQpos v h
      · rw [h]; exact hwx
    have hQ'ind : IsIndep G Q' := fun u v hu hv => by
      simp only [Q', setUnion, singletonB, Bool.or_eq_true, decide_eq_true_eq] at hu hv
      rcases hu with hu | rfl <;> rcases hv with hv | rfl
      · exact hQind u v hu hv
      · exact fun h => hno ⟨u, hu, hs.2 _ _ h⟩
      · exact fun h => hno ⟨v, hv, h⟩
      · exact hs.1 _
    have hsum : sumW w Q' = sumW w Q + w x := by
      rw [sumW_union_disj w (fun v ⟨h1, h2⟩ => by
        simp only [singletonB, decide_eq_true_eq] at h2; rw [h2, hQx] at h1; cases h1)]
      rw [sumW_singleton]
    have hle := hmax (sumW w Q') ⟨Q', hQ'pos, hQ'ind, rfl⟩
    omega

/-- Edge-addition extension to a maximal triangle-free graph on a finite subset. -/
theorem exists_maximal_tf_ext {n : Nat} (R : Rel n) (hs : Simple R) (htf : TriangleFree R)
    (S : BSet n) (hRS : ∀ u v, R u v → S u = true ∧ S v = true) :
    ∃ J : Rel n, Simple J ∧ TriangleFree J ∧
      (∀ u v, R u v → J u v) ∧
      (∀ u v, J u v → S u = true ∧ S v = true) ∧
      (∀ u v, S u = true → S v = true → u ≠ v → ¬ J u v → ∃ z, S z = true ∧ J u z ∧ J v z) := by
  let edgeCount (J : Rel n) : Nat :=
    ((List.finRange n).map (fun u => ((List.finRange n).map (fun v => if adjB J u v then 1 else 0)).sum)).sum
  let P : Nat → Prop := fun m =>
    ∃ J : Rel n, Simple J ∧ TriangleFree J ∧
      (∀ u v, R u v → J u v) ∧ (∀ u v, J u v → S u = true ∧ S v = true) ∧
      edgeCount J = m
  have hex : ∃ m, P m := ⟨edgeCount R, R, hs, htf, fun _ _ h => h, hRS, rfl⟩
  have hbd : ∀ m, P m → m ≤ n * n := by
    rintro m ⟨J, _, _, _, _, rfl⟩
    have h1 : edgeCount J ≤ ((List.finRange n).map (fun _ => n)).sum :=
      list_sum_map_le _ _ _ (fun u _ => by
        have := list_sum_map_le (List.finRange n) (fun v => if adjB J u v then 1 else 0) (fun _ => 1)
          (fun v _ => by cases adjB J u v <;> simp)
        have hc := list_sum_map_const (List.finRange n) 1
        simp [List.length_finRange] at hc this; omega)
    have hc := list_sum_map_const (List.finRange n) n
    simp [List.length_finRange] at hc; omega
  obtain ⟨m, ⟨J, hJs, hJtf, hRJ, hJS, hJm⟩, hmax⟩ := exists_max_nat P (n * n) hex hbd
  refine ⟨J, hJs, hJtf, hRJ, hJS, fun u v hSu hSv hne hnot => ?_⟩
  apply Classical.byContradiction
  intro hno
  let J' : Rel n := fun a b => J a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u)
  have hJ's : Simple J' := ⟨fun a h => by
    rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hJs.1 a h
    · exact hne rfl
    · exact hne rfl,
    fun a b h => by
      rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl (hJs.2 _ _ h)
      · exact .inr (.inr ⟨rfl, rfl⟩)
      · exact .inr (.inl ⟨rfl, rfl⟩)⟩
  have hJ'tf : TriangleFree J' := fun a b c h1 h2 h3 => by
    have aux : ∀ x y z, J x y → J x z → (y = u ∧ z = v) ∨ (y = v ∧ z = u) → False := by
      rintro x y z hxy hxz (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hno ⟨x, (hJS x y hxy).1, hJs.2 _ _ hxy, hJs.2 _ _ hxz⟩
      · exact hno ⟨x, (hJS x y hxy).1, hJs.2 _ _ hxz, hJs.2 _ _ hxy⟩
    have htwo : ∀ p q r, ((p = u ∧ q = v) ∨ (p = v ∧ q = u)) →
        ((p = u ∧ r = v) ∨ (p = v ∧ r = u)) → q = r := by
      rintro p q r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨hp, rfl⟩ | ⟨hp, rfl⟩)
      · rfl
      · exact False.elim (hne hp)
      · exact False.elim (hne hp.symm)
      · rfl
    have hsym_new : ∀ p q, ((p = u ∧ q = v) ∨ (p = v ∧ q = u)) → ((q = u ∧ p = v) ∨ (q = v ∧ p = u)) := by
      rintro p q (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact .inr ⟨rfl, rfl⟩
      · exact .inl ⟨rfl, rfl⟩
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
    · exact hJtf a b c h1 h2 h3
    · exact aux a b c h1 h2 h3
    · exact aux b a c (hJs.2 _ _ h1) h3 h2
    · exact hJs.1 b ((htwo c a b (hsym_new a c h2) (hsym_new b c h3)) ▸ h1)
    · exact aux c a b (hJs.2 _ _ h2) (hJs.2 _ _ h3) h1
    · exact hJs.1 c ((htwo b a c (hsym_new a b h1) h3) ▸ h2)
    · exact hJs.1 c ((htwo a b c h1 h2) ▸ h3)
    · exact False.elim (by
        have hbc := htwo a b c h1 h2
        rcases h3 with ⟨h31, h32⟩ | ⟨h31, h32⟩
        · exact hne (h31.symm.trans (hbc.trans h32))
        · exact hne (h32.symm.trans (hbc.symm.trans h31)))
  have hgt : edgeCount J < edgeCount J' := by
    have hle_row : ∀ a ∈ List.finRange n,
        ((List.finRange n).map (fun b => if adjB J a b then 1 else 0)).sum ≤
        ((List.finRange n).map (fun b => if adjB J' a b then 1 else 0)).sum := fun a _ =>
      list_sum_map_le _ _ _ (fun b _ => by
        cases hJ : adjB J a b
        · simp
        · simp [(adjB_iff J' a b).mpr (.inl ((adjB_iff J a b).mp hJ))])
    have hlt_u : ((List.finRange n).map (fun b => if adjB J u b then 1 else 0)).sum <
        ((List.finRange n).map (fun b => if adjB J' u b then 1 else 0)).sum := by
      have aux : ∀ xs : List (Fin n), v ∈ xs →
          (∀ b ∈ xs, (if adjB J u b then 1 else 0) ≤ (if adjB J' u b then 1 else 0)) →
          (if adjB J u v then 1 else 0) < (if adjB J' u v then 1 else 0) →
          (xs.map (fun b => if adjB J u b then 1 else 0)).sum <
          (xs.map (fun b => if adjB J' u b then 1 else 0)).sum := by
        intro xs hm hle hlt
        induction xs with
        | nil => cases hm
        | cons a r ih =>
          simp only [List.map_cons, List.sum_cons]
          rcases List.mem_cons.mp hm with rfl | hr
          · have := list_sum_map_le r _ _ (fun b hb => hle b (List.mem_cons_of_mem _ hb)); omega
          · have := hle a List.mem_cons_self
            have := ih hr (fun b hb => hle b (List.mem_cons_of_mem _ hb)); omega
      refine aux (List.finRange n) (List.mem_finRange v) (fun b _ => by
        cases hJ : adjB J u b
        · simp
        · simp [(adjB_iff J' u b).mpr (.inl ((adjB_iff J u b).mp hJ))]) ?_
      have h1 : adjB J u v = false := (adjB_false_iff J u v).mpr hnot
      have h2 : adjB J' u v = true := (adjB_iff J' u v).mpr (.inr (.inl ⟨rfl, rfl⟩))
      simp [h1, h2]
    have aux : ∀ xs : List (Fin n), u ∈ xs →
        (∀ a ∈ xs, ((List.finRange n).map (fun b => if adjB J a b then 1 else 0)).sum ≤
          ((List.finRange n).map (fun b => if adjB J' a b then 1 else 0)).sum) →
        ((List.finRange n).map (fun b => if adjB J u b then 1 else 0)).sum <
        ((List.finRange n).map (fun b => if adjB J' u b then 1 else 0)).sum →
        (xs.map (fun a => ((List.finRange n).map (fun b => if adjB J a b then 1 else 0)).sum)).sum <
        (xs.map (fun a => ((List.finRange n).map (fun b => if adjB J' a b then 1 else 0)).sum)).sum := by
      intro xs hm hle hlt
      induction xs with
      | nil => cases hm
      | cons a r ih =>
        simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hm with rfl | hr
        · have := list_sum_map_le r _ _ (fun b hb => hle b (List.mem_cons_of_mem _ hb)); omega
        · have := hle a List.mem_cons_self
          have := ih hr (fun b hb => hle b (List.mem_cons_of_mem _ hb)); omega
    exact aux (List.finRange n) (List.mem_finRange u) hle_row hlt_u
  have hle := hmax (edgeCount J') ⟨J', hJ's, hJ'tf, fun a b h => .inl (hRJ a b h),
    fun a b h => by
      rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hJS a b h
      · exact ⟨hSu, hSv⟩
      · exact ⟨hSv, hSu⟩, rfl⟩
  omega

end GraphHelpers
end BrandtK5
