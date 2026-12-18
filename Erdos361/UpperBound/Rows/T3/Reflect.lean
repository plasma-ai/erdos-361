module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.General.Labels
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Reflection counts in one residue class

A set of members of a submonoid omitting `N` contains no pair summing to `N`. If it lies in
`[u, v]` and in one residue class `c` modulo `e` with `N ≡ 2c`, then it and its reflection
`N - A` are disjoint sets in the same class, inside `[min(u, N - v), max(v, N - u)]`. Counting
the class there gives the bound `max(c - u, v - c) / e` with `c = N / 2`. -/

@[expose] public section

open Filter Topology

namespace Erdos361

/-- **Reflection count.** Members of a submonoid omitting `N`, in `[u, v]` with `v ≤ N` and in
a class `c` modulo `e` with `N ≡ 2c`, number at most `(max(v, N - u) - min(u, N - v) + e) / 2e`. -/
theorem card_le_of_reflect {S : AddSubmonoid ℕ} {N u v e : ℕ} {c : ZMod e} (he : 0 < e)
    (hN : N ∉ S) (huv : u ≤ v) (hv : v ≤ N) (hc : (N : ZMod e) = c + c) (A : Finset ℕ)
    (hA : ∀ z ∈ A, z ∈ S ∧ u ≤ z ∧ z ≤ v ∧ (z : ZMod e) = c) :
    e * (2 * A.card) + min u (N - v) ≤ max v (N - u) + e := by
  classical
  let B := A.image (N - ·)
  have hinj : Set.InjOn (N - ·) (A : Set ℕ) := fun z hz z' hz' h => by
    have h' : N - z = N - z' := h
    have := (hA z hz).2.2.1
    have := (hA z' hz').2.2.1
    omega
  have hB : B.card = A.card := Finset.card_image_of_injOn hinj
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro z hz hzB
    obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp hzB
    have hz'N := (hA z' hz').2.2.1.trans hv
    apply hN
    have hsum := (hA _ hz).1
    have h := S.add_mem hsum (hA z' hz').1
    rwa [Nat.sub_add_cancel hz'N] at h
  have hlabel := card_mul_le_of_same_label (lo := min u (N - v)) (hi := max v (N - u)) he
    (A ∪ B) c (by
      intro z hz
      rcases Finset.mem_union.mp hz with hz | hz
      · obtain ⟨-, hu, hzv, hzc⟩ := hA z hz
        exact ⟨(min_le_left _ _).trans hu, hzv.trans (le_max_left _ _), hzc⟩
      · obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨-, hu, hzv, hzc⟩ := hA z' hz'
        have hz'N := hzv.trans hv
        refine ⟨(min_le_right _ _).trans (by omega), (le_max_right _ _).trans' (by omega), ?_⟩
        rw [Nat.cast_sub hz'N, hc, hzc, add_sub_cancel_right])
  rw [Finset.card_union_of_disjoint hdisj, hB, ← two_mul] at hlabel
  have hmin : min u (N - v) ≤ max v (N - u) := (min_le_left _ _).trans (huv.trans (le_max_left _ _))
  omega

/-- **Reflection count in the limit.** If the sets `A n` satisfy the reflection count at targets
`N n ~ ν n` in `[u n, v n]` with `u n ~ α n`, `v n ~ β n`, and `|A n| / n → μ`, then
`2 e μ + min(α, ν - β) ≤ max(β, ν - α)`. -/
theorem mass_le_of_reflect {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop) {S : ℕ → AddSubmonoid ℕ}
    {A : ℕ → Finset ℕ} {N u v : ℕ → ℕ} {e : ℕ} {μ ν α β : ℝ} (he : 0 < e)
    (hA : Tendsto (fun n => ((A n).card : ℝ) / n) l (𝓝 μ))
    (hN : Tendsto (fun n => (N n : ℝ) / n) l (𝓝 ν)) (hu : Tendsto (fun n => (u n : ℝ) / n) l (𝓝 α))
    (hv : Tendsto (fun n => (v n : ℝ) / n) l (𝓝 β))
    (h : ∀ᶠ n in l, N n ∉ S n ∧ u n ≤ v n ∧ v n ≤ N n ∧ ∃ c : ZMod e, (N n : ZMod e) = c + c ∧
      ∀ z ∈ A n, z ∈ S n ∧ u n ≤ z ∧ z ≤ v n ∧ (z : ZMod e) = c) :
    e * (2 * μ) + min α (ν - β) ≤ max β (ν - α) := by
  have he0 : Tendsto (fun n : ℕ => (e : ℝ) / n) l (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (e : ℝ)).mono_left hl
  have hlhs := ((hA.const_mul 2).const_mul (e : ℝ)).add (hu.min (hN.sub hv))
  have hrhs := (hv.max (hN.sub hu)).add he0
  rw [add_zero] at hrhs
  refine le_of_tendsto_of_tendsto hlhs hrhs ?_
  filter_upwards [h, hl (eventually_gt_atTop 0)] with n hn hn0
  obtain ⟨hNS, huv, hvN, c, hc, hAc⟩ := hn
  have hfin := card_le_of_reflect he hNS huv hvN hc (A n) hAc
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hreal : (e : ℝ) * (2 * (A n).card) + min (u n : ℝ) ((N n : ℝ) - v n) ≤
      max (v n : ℝ) ((N n : ℝ) - u n) + e := by
    have h' : ((e * (2 * (A n).card) + min (u n) (N n - v n) : ℕ) : ℝ) ≤
        ((max (v n) (N n - u n) + e : ℕ) : ℝ) := by exact_mod_cast hfin
    push_cast [Nat.cast_sub hvN, Nat.cast_sub (huv.trans hvN)] at h'
    exact h'
  have hdiv := div_le_div_of_nonneg_right hreal hn'.le
  simp only [add_div, mul_div_assoc] at hdiv
  rw [← min_div_div_right hn'.le, ← max_div_div_right hn'.le, sub_div, sub_div] at hdiv
  simpa only [mul_div_assoc] using hdiv

end Erdos361
