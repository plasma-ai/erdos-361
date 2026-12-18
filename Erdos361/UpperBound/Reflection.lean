module

public import Erdos361.Reciprocal.Definitions
public import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Tactic.Linarith

/-! # Reflection of the repetition-avoiding maximum -/

@[expose] public section

namespace Erdos361

/-- The extremum at cutoff E when any generator may be used more than once. -/
noncomputable def repetitionMaximum (E n : ℕ) : ℕ := by
  classical
  exact (((Finset.Icc 1 E).powerset).filter
    (fun A : Finset ℕ => n ∉ AddSubmonoid.closure (A : Set ℕ))).sup Finset.card

/-- Complete every complementary pair by adjoining its large member if needed.
All integers above the target can also be adjoined. -/
private def reflectedCompletion (S : AddSubmonoid ℕ) (n : ℕ) : AddSubmonoid ℕ where
  carrier := {x | x ∈ S ∨ n < x ∨ n / 2 < x ∧ n - x ∉ S}
  zero_mem' := Or.inl S.zero_mem
  add_mem' := by
    intro x y hx hy
    change _ ∨ _ ∨ _ at hx hy ⊢
    by_cases hs : n < x + y
    · exact Or.inr (Or.inl hs)
    rcases hx with hx | hx | ⟨hx, hnx⟩
    · rcases hy with hy | hy | ⟨hy, hny⟩
      · exact Or.inl (S.add_mem hx hy)
      · omega
      · refine Or.inr (Or.inr ⟨by omega, ?_⟩)
        intro hz
        apply hny
        simpa only [show n - (x + y) + x = n - y by omega] using S.add_mem hz hx
    · omega
    · rcases hy with hy | hy | ⟨hy, _⟩
      · refine Or.inr (Or.inr ⟨by omega, ?_⟩)
        intro hz
        apply hnx
        simpa only [show n - (x + y) + y = n - x by omega] using S.add_mem hz hy
      · omega
      · omega

private theorem le_reflectedCompletion (S : AddSubmonoid ℕ) (n : ℕ) :
    S ≤ reflectedCompletion S n := fun _ hx => Or.inl hx

private theorem reflectedCompletion_omits {S : AddSubmonoid ℕ} {n : ℕ} (hn : n ∉ S) :
    n ∉ reflectedCompletion S n := by
  intro h
  change _ ∨ _ ∨ _ at h
  rcases h with h | h | ⟨_, h⟩
  · exact hn h
  · omega
  · exact h (by simp)

private theorem reflectedCompletion_pair {S : AddSubmonoid ℕ} {n x : ℕ}
    (hn : n ∉ S) (hx : x ≤ n) (hne : x ≠ n - x) :
    x ∈ reflectedCompletion S n ↔ n - x ∉ reflectedCompletion S n := by
  let T := reflectedCompletion S n
  change x ∈ T ↔ n - x ∉ T
  constructor
  · intro hxT hyT
    exact reflectedCompletion_omits hn (show n ∈ T by
      simpa [Nat.add_sub_of_le hx] using T.add_mem hxT hyT)
  · intro hyT
    by_cases hxS : x ∈ S
    · exact le_reflectedCompletion S n hxS
    · by_cases hbig : n / 2 < x
      · exact Or.inr (Or.inr ⟨hbig, fun h => hyT (le_reflectedCompletion S n h)⟩)
      · exfalso
        apply hyT
        change _ ∨ _ ∨ _
        exact Or.inr (Or.inr ⟨by omega, by simpa only [show n - (n-x) = x by omega] using hxS⟩)

private theorem reflectedCompletion_mid {S : AddSubmonoid ℕ} {n x : ℕ} (hn : n ∉ S)
    (heq : x + x = n) : x ∉ reflectedCompletion S n := by
  intro hx
  apply reflectedCompletion_omits hn
  exact heq ▸ (reflectedCompletion S n).add_mem hx hx

private theorem card_le_repetitionMaximum {S : AddSubmonoid ℕ} {A : Finset ℕ} {n E : ℕ}
    (hn : n ∉ S) (hE : A ⊆ Finset.Icc 1 E) (hS : (A : Set ℕ) ⊆ S) :
    A.card ≤ repetitionMaximum E n := by
  classical
  exact Finset.le_sup (s := ((Finset.Icc 1 E).powerset.filter
    (fun B : Finset ℕ => n ∉ AddSubmonoid.closure (B : Set ℕ)))) (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hE, fun h => hn (AddSubmonoid.closure_le.mpr hS h)⟩)

private theorem repetitionMaximum_attained (E : ℕ) {n : ℕ} (hn : 0 < n) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 E ∧ n ∉ AddSubmonoid.closure (A : Set ℕ) ∧
      repetitionMaximum E n = A.card := by
  classical
  let candidates := (Finset.Icc 1 E).powerset.filter (fun A : Finset ℕ => n ∉ AddSubmonoid.closure (A : Set ℕ))
  have hempty : (∅ : Finset ℕ) ∈ candidates := by
    simp [candidates, AddSubmonoid.mem_bot, hn.ne']
  obtain ⟨A, hA, hmax⟩ := Finset.exists_mem_eq_sup candidates ⟨_, hempty⟩ Finset.card
  have := Finset.mem_filter.mp hA
  exact ⟨A, Finset.mem_powerset.mp this.1, this.2, hmax⟩

private theorem card_filtered_prefix_succ (S : Set ℕ) [DecidablePred (· ∈ S)] (k : ℕ) :
    ((Finset.Icc 1 (k + 1)).filter (· ∈ S)).card =
      ((Finset.Icc 1 k).filter (· ∈ S)).card + (if k + 1 ∈ S then 1 else 0) := by
  have h : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [h, Finset.filter_insert]
  by_cases hk : k + 1 ∈ S
  · simp [hk, Finset.mem_Icc]
  · simp [hk]

/-- An exact choice from each distinct complementary pair determines the prefix count
above the midpoint. An even midpoint is omitted. -/
theorem paired_prefix_count (S : Set ℕ) [DecidablePred (· ∈ S)] {n E : ℕ}
    (hhalf : n / 2 ≤ E) (hEn : E < n)
    (hp : ∀ x, 0 < x → x < n → x ≠ n - x → (x ∈ S ↔ n - x ∉ S))
    (hmid : ∀ x, x + x = n → x ∉ S) :
    ((Finset.Icc 1 E).filter (· ∈ S)).card = E - n / 2 +
      ((Finset.Icc 1 (n - E - 1)).filter (· ∈ S)).card := by
  induction E, hhalf using Nat.le_induction with
  | base =>
    have hset : (Finset.Icc 1 (n / 2)).filter (· ∈ S) =
        (Finset.Icc 1 (n - n / 2 - 1)).filter (· ∈ S) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hlo, hhi⟩, hx⟩
        refine ⟨⟨hlo, ?_⟩, hx⟩
        by_contra! hnot
        exact hmid x (by omega) hx
      · rintro ⟨⟨hlo, hhi⟩, hx⟩
        exact ⟨⟨hlo, by omega⟩, hx⟩
    simp [hset]
  | succ k hk ih =>
    have hbefore := ih (by omega)
    have hcomp : n - k - 1 = (n - (k+1) - 1) + 1 := by omega
    have hsum : k + 1 - n / 2 = (k - n / 2) + 1 := by omega
    rw [hcomp, card_filtered_prefix_succ] at hbefore
    rw [card_filtered_prefix_succ, hsum]
    have hs := hp (k + 1) (by omega) (by omega) (by omega)
    have heq : n - (k+1) = n - (k+1) - 1 + 1 := by omega
    rw [heq] at hs
    by_cases hx : k + 1 ∈ S
    · have hy := hs.mp hx
      simp [hx, hy] at hbefore ⊢
      omega
    · have hy : n - (k + 1) - 1 + 1 ∈ S := by
        by_contra hnot
        exact hx (hs.mpr hnot)
      simp [hx, hy] at hbefore ⊢
      omega

/-- With at most one choice in each pair, the same expression bounds the prefix
count from above, without extending the set to a maximal one. -/
theorem unpaired_prefix_count_le (S : Set ℕ) [DecidablePred (· ∈ S)] {n E : ℕ}
    (hhalf : n / 2 ≤ E) (hEn : E < n)
    (hp : ∀ x, 0 < x → x < n → x ∈ S → n - x ∉ S) :
    ((Finset.Icc 1 E).filter (· ∈ S)).card ≤ E - n / 2 +
      ((Finset.Icc 1 (n - E - 1)).filter (· ∈ S)).card := by
  induction E, hhalf using Nat.le_induction with
  | base =>
    simp only [Nat.sub_self, zero_add]
    apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
    refine ⟨⟨hx.1.1, ?_⟩, hx.2⟩
    by_contra! hnot
    have heq : n - x = x := by omega
    apply hp x (by omega) (by omega) hx.2
    exact heq.symm ▸ hx.2
  | succ k hk ih =>
    have hbefore := ih (by omega)
    have hcomp : n - k - 1 = (n - (k+1) - 1) + 1 := by omega
    have hsum : k + 1 - n / 2 = (k - n / 2) + 1 := by omega
    rw [hcomp, card_filtered_prefix_succ] at hbefore
    rw [card_filtered_prefix_succ, hsum]
    by_cases hx : k + 1 ∈ S
    · have hy := hp (k + 1) (by omega) (by omega) hx
      have heq : n - (k+1) = n - (k+1) - 1 + 1 := by omega
      rw [heq] at hy
      simp [hx, hy] at hbefore ⊢
      omega
    · simp [hx]
      split at hbefore <;> omega

/-- Adjoining the missing upper-half members preserves the optimum at any cutoff. -/
private theorem repetitionMaximum_completed (E : ℕ) {n : ℕ} (hn : 0 < n) : by
    classical
    exact ∃ S : AddSubmonoid ℕ, n ∉ S ∧ repetitionMaximum E n =
      ((Finset.Icc 1 E).filter (· ∈ reflectedCompletion S n)).card := by
  classical
  obtain ⟨A, hE, hnA, hA⟩ := repetitionMaximum_attained E hn
  let S := AddSubmonoid.closure (A : Set ℕ)
  let T := reflectedCompletion S n
  change n ∉ S at hnA
  refine ⟨S, hnA, le_antisymm ?_ ?_⟩
  · rw [hA]
    apply Finset.card_le_card
    intro x hx
    exact Finset.mem_filter.mpr ⟨hE hx, le_reflectedCompletion S n (AddSubmonoid.subset_closure hx)⟩
  · apply card_le_repetitionMaximum (S := T) (reflectedCompletion_omits hnA)
    · exact Finset.filter_subset ..
    · exact fun x hx => (Finset.mem_filter.mp hx).2

/-- Reflection for the finite extremum with repeated summands allowed. -/
theorem repetitionMaximum_reflection {E n : ℕ} (hhalf : n / 2 ≤ E) (hEn : E < n) :
    repetitionMaximum E n = E - n / 2 + repetitionMaximum (n - E - 1) n := by
  classical
  have paired (S : AddSubmonoid ℕ) (hn : n ∉ S) :
      ((Finset.Icc 1 E).filter (· ∈ reflectedCompletion S n)).card = E - n / 2 +
        ((Finset.Icc 1 (n - E - 1)).filter (· ∈ reflectedCompletion S n)).card :=
    paired_prefix_count (reflectedCompletion S n : Set ℕ) hhalf hEn
      (fun _ _ h hx => reflectedCompletion_pair hn h.le hx)
      (fun _ hx => reflectedCompletion_mid hn hx)
  have eligible (S : AddSubmonoid ℕ) (hn : n ∉ S) (k : ℕ) :
      ((Finset.Icc 1 k).filter (· ∈ reflectedCompletion S n)).card ≤ repetitionMaximum k n :=
    card_le_repetitionMaximum (S := reflectedCompletion S n) (reflectedCompletion_omits hn)
      (Finset.filter_subset ..) (fun _ hx => (Finset.mem_filter.mp hx).2)
  apply le_antisymm
  · obtain ⟨S, hn, attain⟩ := repetitionMaximum_completed E (by omega : 0 < n)
    rw [attain, paired S hn]
    exact Nat.add_le_add_left (eligible S hn _) _
  · obtain ⟨S, hn, attain⟩ := repetitionMaximum_completed (n - E - 1) (by omega : 0 < n)
    rw [attain, ← paired S hn]
    exact eligible S hn E

/-- Omission from the generated monoid also forbids sums of distinct members. -/
theorem avoids_of_not_mem_closure {n : ℕ} {A : Finset ℕ}
    (hn : n ∉ AddSubmonoid.closure (A : Set ℕ)) : Avoids A n := by
  intro B hB hsum
  apply hn
  rw [← hsum]
  apply AddSubmonoid.sum_mem
  exact fun x hx => AddSubmonoid.subset_closure (Finset.mem_powerset.mp hB hx)

/-- A repetition-avoiding construction is eligible for the distinct-sum maximum. -/
theorem repetitionMaximum_le_maximumSizeReal {E n : ℕ} (hn : 0 < n) {c : ℝ}
    (hE : E ≤ ⌊c * n⌋₊) : repetitionMaximum E n ≤ maximumSizeReal c n := by
  classical
  obtain ⟨A, hsub, havoid, hcard⟩ := repetitionMaximum_attained E hn
  rw [hcard]
  apply Finset.le_sup (s := ((Finset.Icc 1 ⌊c * n⌋₊).powerset.filter (fun B => Avoids B n)))
    (f := Finset.card)
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
    (hsub.trans (Finset.Icc_subset_Icc le_rfl hE)), avoids_of_not_mem_closure havoid⟩

/-- Any low-cutoff construction omitting the target with repetitions supplies a
reflected lower bound for the original distinct-summand maximum. -/
theorem reflected_lower_of_not_mem_closure {A : Finset ℕ} {n E : ℕ} {c : ℝ}
    (hhalf : n / 2 ≤ E) (hEn : E < n) (hcut : E ≤ ⌊c * n⌋₊)
    (hA : A ⊆ Finset.Icc 1 (n - E - 1)) (hnA : n ∉ AddSubmonoid.closure (A : Set ℕ)) :
    E - n / 2 + A.card ≤ maximumSizeReal c n := by
  have hlow := card_le_repetitionMaximum (S := AddSubmonoid.closure (A : Set ℕ))
    hnA hA AddSubmonoid.subset_closure
  calc
    _ ≤ E - n / 2 + repetitionMaximum (n - E - 1) n := Nat.add_le_add_left hlow _
    _ = repetitionMaximum E n := (repetitionMaximum_reflection hhalf hEn).symm
    _ ≤ _ := repetitionMaximum_le_maximumSizeReal (by omega) hcut

private theorem repetitionMaximum_le_succ_cutoff {n E F : ℕ} (hn : 0 < n) (hEF : E ≤ F + 1) :
    repetitionMaximum E n ≤ repetitionMaximum F n + 1 := by
  classical
  obtain ⟨A, hA, hmiss, hcard⟩ := repetitionMaximum_attained E hn
  let B := A.erase (F + 1)
  have hBF : B ⊆ Finset.Icc 1 F := by
    intro x hx
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hx
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (hA hmem)
    exact Finset.mem_Icc.mpr ⟨hlo, by omega⟩
  have hB := card_le_repetitionMaximum (S := AddSubmonoid.closure (A : Set ℕ)) hmiss hBF
    (fun _ hx => AddSubmonoid.subset_closure (Finset.mem_of_mem_erase hx))
  have hsize : A.card ≤ B.card + 1 := by
    by_cases ha : F + 1 ∈ A
    · simp [B, Finset.card_erase_add_one ha]
    · simp [B, Finset.erase_eq_of_notMem ha]
  omega

/-- The large-cutoff maximum supplies the reflected small-cutoff bound, with
one site for the complementary endpoints and one for integer rounding. -/
theorem distinct_reflected_lower_of_transfer {ε c : ℝ} {n : ℕ} (hn : 0 < n)
    (hc : 1 / 2 ≤ c) (hu : c < 1)
    (htransfer : ∀ E ≤ n, (Reciprocal.intervalMaximumSize E n : ℝ) ≤
      repetitionMaximum E n + ε * n) :
    (maximumSizeReal (1 - c) n : ℝ) + (c - 1 / 2) * n ≤
      maximumSizeReal c n + ε * n + 2 := by
  let E := ⌊c * n⌋₊
  let F := ⌊(1-c) * n⌋₊
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hncn : 0 ≤ c*(n:ℝ) := mul_nonneg (by linarith) hn'.le
  have hE : E < n := (Nat.floor_lt hncn).mpr (by nlinarith)
  have hF : F ≤ n := by
    have bound : (F : ℝ) ≤ (1-c)*n := Nat.floor_le (mul_nonneg (by linarith) hn'.le)
    exact_mod_cast (show (F : ℝ) ≤ n by nlinarith)
  have hElow : (E : ℝ) ≤ c*n := Nat.floor_le hncn
  have hFlow : (F : ℝ) ≤ (1-c)*n := Nat.floor_le (mul_nonneg (by linarith) hn'.le)
  have hEup : c*n < (E : ℝ) + 1 := Nat.lt_floor_add_one _
  have hhalf' : (↑(n / 2) : ℝ) ≤ (n : ℝ) / 2 := by
    have : 2 * (↑(n / 2) : ℝ) ≤ n := by exact_mod_cast (show 2*(n/2) ≤ n by omega)
    linarith
  have hhalf : n / 2 ≤ E := Nat.le_floor (by nlinarith)
  have hsum : E + F ≤ n := by exact_mod_cast (show (E : ℝ) + F ≤ n by linarith)
  have hG := repetitionMaximum_le_succ_cutoff (F := n-E-1) hn (by omega : F ≤ n-E-1+1)
  have href := repetitionMaximum_reflection hhalf hE
  have hmax := repetitionMaximum_le_maximumSizeReal hn (le_refl E : E ≤ ⌊c*(n:ℝ)⌋₊)
  have hcomb : (repetitionMaximum F n : ℝ) + E - (↑(n / 2) : ℝ) ≤
      maximumSizeReal c n + 1 := by
    have : repetitionMaximum F n + E ≤ maximumSizeReal c n + n/2 + 1 := by omega
    have hreal : (repetitionMaximum F n : ℝ) + E ≤ maximumSizeReal c n + (↑(n/2) : ℝ) + 1 :=
      by exact_mod_cast this
    linarith
  have hD : (maximumSizeReal (1-c) n : ℝ) ≤ repetitionMaximum F n + ε*n := htransfer F hF
  nlinarith

/-- Pairing the middle region bounds the distinct-sum extremum at the larger
endpoint. The possible midpoint accounts for the additive unit. -/
theorem distinctMaximum_reflection_upper_parity {n E : ℕ} (hhalf : n / 2 ≤ E) (hlt : E < n) :
    Reciprocal.intervalMaximumSize E n ≤ E - n / 2 +
      Reciprocal.intervalMaximumSize (n-E-1) n + (1 - n % 2) := by
  classical
  apply Reciprocal.intervalMaximumSize_le
  intro A hA ha
  let kept := fun x : ℕ => x ≤ n - E - 1
  let low := A.filter kept
  let middle := A.filter fun x => ¬kept x
  have hlow : low.card ≤ Reciprocal.intervalMaximumSize (n-E-1) n := by
    apply Reciprocal.le_intervalMaximumSize
    · intro x hx
      obtain ⟨hxA, hp⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hA hxA)).1,hp⟩
    · intro B hB
      exact ha B (Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hB).trans (Finset.filter_subset ..)))
  let slot := fun x : ℕ => max x (n-x)
  have hm : Set.MapsTo slot middle (Finset.Icc (n - n/2) E) := by
    intro x h
    obtain ⟨hxA, hp⟩ := Finset.mem_filter.mp h
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp (hA hxA)
    change ¬ x ≤ n - E - 1 at hp
    apply Finset.mem_Icc.mpr
    dsimp [slot]
    omega
  have hi : (middle : Set ℕ).InjOn slot := by
    intro x hx y hy hs
    obtain ⟨hx',_⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy',_⟩ := Finset.mem_filter.mp hy
    have h1 := (Finset.mem_Icc.mp (hA hx')).2
    have h2 := (Finset.mem_Icc.mp (hA hy')).2
    by_contra hne
    have hsub : ({x,y} : Finset ℕ) ⊆ A := Finset.insert_subset hx' (Finset.singleton_subset_iff.mpr hy')
    have hneq := ha {x,y} (Finset.mem_powerset.mpr hsub)
    have : x + y ≠ n := by simpa [hne] using hneq
    dsimp [slot] at hs
    omega
  have hc := Finset.card_le_card_of_injOn slot hm hi
  rw [Nat.card_Icc] at hc
  have hs : low.card + middle.card = A.card := Finset.card_filter_add_card_filter_not kept
  omega

theorem distinctMaximum_reflection_upper {n E : ℕ} (hhalf : n / 2 ≤ E) (hlt : E < n) :
    Reciprocal.intervalMaximumSize E n ≤ E - n / 2 +
      Reciprocal.intervalMaximumSize (n-E-1) n + 1 := by
  have := distinctMaximum_reflection_upper_parity hhalf hlt
  omega

end Erdos361
