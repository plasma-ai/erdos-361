module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Primes
import Erdos361.UpperBound.Shared.Receiver
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Physical counts for the terminal stabilizer quotients -/

@[expose] public section

open OpenMathAgents (sumFinset)

namespace Erdos361.A16

open Shared

/-- A prefix supported on `A` is the disjoint union of its positive label fibers. -/
theorem prefixCard_eq_sum_labels {S : AddSubmonoid ℕ} {T e : ℕ} (A : Finset (ZMod e))
    (hA : ∀ z : ℕ, 1 ≤ z → z ≤ T → z ∈ S → (z : ZMod e) ∈ A) :
    semigroupPrefixCard S T = ∑ r ∈ A, (labelMembers S T e r).card := by
  classical
  unfold semigroupPrefixCard
  rw [Finset.card_eq_sum_card_fiberwise (f := fun z : ℕ => (z : ZMod e)) (t := A)]
  · simp only [labelMembers, Finset.filter_filter]
  · intro z hz
    obtain ⟨hzT, hzS⟩ := Finset.mem_filter.mp hz
    exact hA z (Finset.mem_Icc.mp hzT).1 (Finset.mem_Icc.mp hzT).2 hzS

/-- A prefix label has at most its width divided by the lattice step, up to one endpoint. -/
theorem labelCard_le_width {S : AddSubmonoid ℕ} {T e : ℕ} {r : ZMod e} (he : 0 < e)
    (hyT : leastPositive S ≤ T) :
    ((labelMembers S T e r).card : ℝ) ≤ ((T : ℝ) - leastPositive S) / e + 1 := by
  have hcount : (e : ℤ) * (labelMembers S T e r).card ≤ (T : ℤ) - leastPositive S + e := by
    have := mul_card_le_of_modEq (F := labelMembers S T e r)
      (A := leastPositive S) (B := T)
      (fun z hz => by
        obtain ⟨⟨hz1, hzT⟩, hzS, -⟩ := mem_labelMembers.mp hz
        have hyz : leastPositive S ≤ z := Nat.sInf_le (show 0 < z ∧ z ∈ S from ⟨hz1, hzS⟩)
        exact ⟨by exact_mod_cast hyz, by exact_mod_cast hzT⟩)
      (fun z hz z' hz' => (ZMod.natCast_eq_natCast_iff _ _ _).mp
        ((mem_labelMembers.mp hz).2.2.trans (mem_labelMembers.mp hz').2.2.symm))
    have hn : (0 : ℤ) ≤ (T : ℤ) - leastPositive S + e := by omega
    rwa [max_eq_right hn] at this
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hcast : (e : ℝ) * (labelMembers S T e r).card ≤ (T : ℝ) - leastPositive S + e := by
    exact_mod_cast hcount
  have hdiv : ((labelMembers S T e r).card : ℝ) ≤ ((T : ℝ) - leastPositive S + e) / e :=
    (le_div_iff₀ he').mpr (by rwa [mul_comm])
  rwa [add_div, div_self he'.ne'] at hdiv

/-- A prefix supported on three order-eleven labels has a thin label if a five-letter
word reaches the target residue. The word is tested in integer quotient coordinates. -/
theorem threeLabels_card_le {S : AddSubmonoid ℕ} {T n p : ℕ} {A : Finset (ZMod 11)}
    (hp : p.Prime) (hn : n ∉ S) (hnlarge : 50 ≤ n) (hyT : leastPositive S ≤ T)
    (hwidth : T - leastPositive S < 11 * p) (hhi : 5 * T < n + 11 * p)
    (hlo : n < 5 * leastPositive S + 11 * p) (hcard : A.card = 3)
    (hA : ∀ z : ℕ, 1 ≤ z → z ≤ T → z ∈ S → (z : ZMod 11) ∈ A)
    (hne : ∀ r ∈ A, (labelMembers S T 11 r).Nonempty) :
    (semigroupPrefixCard S T : ℝ) ≤ 2 * (((T : ℝ) - leastPositive S) / 11 + 1) + (p + 3) / 5 := by
  classical
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hAll := cauchyDavenportMulti 11 5 (fun _ => A) (by decide)
    (fun _ => Finset.card_pos.mp (by omega : 0 < A.card))
  have hAll' : (sumFinset (fun _ : Fin 5 => A)).card = 11 := by
    simp [hcard] at hAll
    exact le_antisymm ((Finset.card_le_univ _).trans_eq (ZMod.card 11)) hAll
  have hhit : (n : ZMod 11) ∈ sumFinset (fun _ : Fin 5 => A) := by
    have hfull : sumFinset (fun _ : Fin 5 => A) = Finset.univ := by
      apply Finset.eq_univ_of_card
      simpa [ZMod.card] using hAll'
    simp [hfull]
  obtain ⟨r, hr, hsum⟩ := (OpenMathAgents.mem_sumFinset_iff _ _).mp hhit
  let X : Fin 5 → Finset ℕ := fun i => (labelMembers S T 11 (r i)).image (· / 11)
  let v : ℕ := ∑ i, (r i).val
  let τ : ℕ := (n - v) / 11
  have hv : v ≤ 50 := by
    calc v ≤ ∑ _ : Fin 5, 10 := Finset.sum_le_sum fun i _ => by have := (r i).val_lt; omega
      _ = 50 := by decide
  have hvmod : (v : ZMod 11) = n := by dsimp [v]; push_cast; simpa using hsum
  have hτrep : 11 * τ + v = n := by
    have hdvd : 11 ∣ n - v := (Nat.modEq_iff_dvd' (hv.trans hnlarge)).mp
      ((ZMod.natCast_eq_natCast_iff _ _ _).mp hvmod)
    dsimp [τ]
    rw [Nat.mul_div_cancel' hdvd]
    omega
  have hrepre (i : Fin 5) {z : ℕ} (hz : z ∈ labelMembers S T 11 (r i)) :
      11 * (z / 11) + (r i).val = z := by
    rw [← (mem_labelMembers.mp hz).2.2, ZMod.val_natCast]
    exact Nat.div_add_mod z 11
  have hXcard (i : Fin 5) : (X i).card = (labelMembers S T 11 (r i)).card := by
    apply Finset.card_image_of_injOn
    intro z hz z' hz' h
    change z / 11 = z' / 11 at h
    have h₁ := hrepre i hz
    have h₂ := hrepre i hz'
    omega
  have hXsums (f : Fin 5 → ℕ) (hf : ∀ i, f i ∈ X i) :
      ∃ z : Fin 5 → ℕ, (∀ i, z i ∈ labelMembers S T 11 (r i)) ∧
        ∑ i, z i = 11 * (∑ i, f i) + v := by
    choose z hz hzf using fun i => Finset.mem_image.mp (hf i)
    refine ⟨z, hz, ?_⟩
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [← hzf i, hrepre i (hz i)]
  have hsumle := card_sum_le_of_prime hp X (τ := τ) (by decide) (fun i => (hne _ (hr i)).image _)
      (fun i x hx x' hx' => by
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp hx'
        have hzmem := mem_labelMembers.mp hz
        have hz'mem := mem_labelMembers.mp hz'
        have hyz : leastPositive S ≤ z := Nat.sInf_le ⟨hzmem.1.1, hzmem.2.1⟩
        have hyz' : leastPositive S ≤ z' := Nat.sInf_le ⟨hz'mem.1.1, hz'mem.2.1⟩
        have h₁ := hrepre i hz
        have h₂ := hrepre i hz'
        rw [abs_lt]
        omega)
      (fun f hf => by
        obtain ⟨z, hz, hzf⟩ := hXsums f hf
        have huz : ∑ i, z i ≤ 5 * T := by
          simpa [Finset.sum_const, nsmul_eq_mul] using
            (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (mem_labelMembers.mp (hz i)).1.2)
        have hleast (i : Fin 5) : leastPositive S ≤ z i :=
          Nat.sInf_le (show 0 < z i ∧ z i ∈ S from
            ⟨(mem_labelMembers.mp (hz i)).1.1, (mem_labelMembers.mp (hz i)).2.1⟩)
        have hlz : 5 * leastPositive S ≤ ∑ i, z i := by
          simpa [Finset.sum_const, nsmul_eq_mul] using
            (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hleast i)
        rw [abs_lt]
        omega)
      (fun hτ => by
        obtain ⟨f, hf, hft⟩ := (OpenMathAgents.mem_sumFinset_iff _ _).mp hτ
        obtain ⟨z, hz, hzf⟩ := hXsums f hf
        rw [hft, hτrep] at hzf
        exact hn (hzf ▸ S.sum_mem fun i _ => (mem_labelMembers.mp (hz i)).2.1))
  have hsumle' : ∑ i, ((labelMembers S T 11 (r i)).card : ℝ) ≤ (p : ℝ) + 3 := by
    simp only [hXcard, show p + 5 - 2 = p + 3 by omega] at hsumle
    exact_mod_cast hsumle
  obtain ⟨i, hi⟩ : ∃ i, ((labelMembers S T 11 (r i)).card : ℝ) ≤ (p + 3) / 5 := by
    by_contra! h
    have hlt := Finset.sum_lt_sum_of_nonempty (s := Finset.univ)
      (f := fun _ : Fin 5 => ((p : ℝ) + 3) / 5)
      (g := fun i => ((labelMembers S T 11 (r i)).card : ℝ)) Finset.univ_nonempty (fun i _ => h i)
    norm_num [Finset.sum_const, nsmul_eq_mul] at hlt
    linarith
  rw [prefixCard_eq_sum_labels A hA, Nat.cast_sum, ← Finset.sum_erase_add _ _ (hr i)]
  have hrest := Finset.sum_le_sum (s := A.erase (r i))
    (fun j _ => labelCard_le_width (r := j) (by decide : 0 < 11) hyT)
  have herase : (A.erase (r i)).card = 2 := by rw [Finset.card_erase_of_mem (hr i), hcard]
  norm_num [Finset.sum_const, nsmul_eq_mul, herase] at hrest
  linarith

end Erdos361.A16
