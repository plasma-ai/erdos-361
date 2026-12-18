module

public import Erdos361.Exact.SevenEarlyRate
public import Erdos361.Exact.SevenEarlySat
import Erdos361.UpperBound.Shared.KneserQuotient
import Mathlib.Tactic.Linarith

/-! # The Kneser bounds for the triple and the translated words -/

@[expose] public section

open Filter
open scoped Pointwise
open OpenMathAgents (sumFinset mem_sumFinset_iff)

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s ell : ℝ}
    {e h : ℕ} {b : ZMod e} {A B E : Finset (ZMod e)}

/-- A sum containing zero and omitting the target has a stabilizer
quotient whose order does not divide sixty. -/
private theorem seven_early_quotient (D : SevenEarlyData U S P a s)
    (H : SevenEarlySat D e b A B ell) {k : ℕ} (hk : 0 < k)
    (X : Fin k → Finset (ZMod e)) (hz : ∀ i, 0 ∈ X i) (hm : b ∉ sumFinset X) :
    ∃ l : ℕ, l ∣ e ∧ ¬ l ∣ 60 ∧
      (∑ i, ((X i).image (ZMod.cast : ZMod e → ZMod l)).card) + 2 ≤ l + k ∧
      ∀ i, (X i).card * l ≤ ((X i).image (ZMod.cast : ZMod e → ZMod l)).card * e := by
  let _ : NeZero e := ⟨by have := H.he; omega⟩
  obtain ⟨l, hd, _, hpre, _, _, hfull, hsize⟩ :=
    Shared.kneserZModQuotient e k X hk (fun i => ⟨0, hz i⟩)
  refine ⟨l, hd, ?_, hfull b hm, hsize⟩
  intro hl
  obtain ⟨n, hn, hb⟩ := (D.hd.and H.hb).exists
  have hb₀ : (b.cast : ZMod l) = 0 := by
    rw [← hb, ZMod.cast_natCast hd, ZMod.natCast_eq_zero_iff]
    exact hl.trans hn
  apply hm ((hpre b).mpr _)
  rw [hb₀]
  exact (mem_sumFinset_iff _ _).mpr
    ⟨0, fun i => Finset.mem_image.mpr ⟨0, hz i, ZMod.cast_zero⟩, by simp⟩

/-- A proper quotient has strictly more than half its classes
occupied by the image of the half support. -/
private theorem seven_early_word {l c u v : ℕ} (ho : Odd e) (hd : l ∣ e)
    (hh : 0 < h) (hv : 0 < v) (hc : 2 * c + 1 = e) (hu : c * l ≤ u * e)
    (hk : u + h * v + 2 ≤ l + (h + 1)) :
    v ≤ 1 + (l - (if l = e then 1 else 3)) / (2 * h) := by
  have hpred : (v - 1) * h + h = h * v := by
    rw [← Nat.succ_mul, show (v - 1).succ = v by omega, Nat.mul_comm]
  have hcap : (v - 1) * (2 * h) ≤ l - (if l = e then 1 else 3) := by
    rw [Nat.mul_left_comm]
    split_ifs with hle
    · subst l
      have hcu := Nat.le_of_mul_le_mul_right hu (show 0 < e by omega)
      omega
    · have hlt := lt_of_le_of_ne (Nat.le_of_dvd (by omega : 0 < e) hd) hle
      have hstrong : l < 2 * u := by
        obtain ⟨q, hq⟩ := Odd.of_dvd_nat ho hd
        by_contra! h
        have hm := Nat.mul_le_mul_right e (show 2 * u + 1 ≤ l by omega)
        nlinarith only [hm, hu, hlt, congrArg (· * l) hc]
      omega
  have := (Nat.le_div_iff_mul_le (by omega : 0 < 2 * h)).mpr hcap
  omega

/-- Use the triple of the larger support in the first interval.
For each longer word, quotient its sum with the half support. -/
theorem seven_early_rank_rate (D : SevenEarlyData U S P a s)
    (H : SevenEarlySat D e b A B ell) (he : 11 ≤ e)
    (hE : E ⊆ B) (hzero : 0 ∈ E) (hh : 0 < h)
    (hmiss : b ∉ sumFinset (Fin.cons (A + B) (fun _ : Fin h => E))) :
    (E.card : ℝ) ≤ (e : ℝ) * sevenEarlyRate e h := by
  have he₀ : 0 < e := by omega
  by_cases hh₁ : h = 1
  · subst h
    have hm : b ∉ sumFinset (fun _ : Fin 3 => B) := by
      change b ∉ (0 : Finset (ZMod e)) + B + B + B
      rw [zero_add]
      exact H.hthree
    obtain ⟨l, hd, hn, hk, hsize⟩ := seven_early_quotient D H (by decide : 0 < 3)
      (fun _ => B) (fun _ => H.hB₀) hm
    have hcard : (B.image (ZMod.cast : ZMod e → ZMod l)).card ≤ (l + 1) / 3 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hk
      omega
    apply seven_early_rank_le_rate he₀ hd hn
    exact (Nat.mul_le_mul_right l (Finset.card_le_card hE)).trans
      ((hsize 0).trans (Nat.mul_le_mul_right e (by simpa [sevenEarlyRank] using hcard)))
  let X : Fin (h + 1) → Finset (ZMod e) := Fin.cons (A + B) (fun _ : Fin h => E)
  have hz (i : Fin (h + 1)) : 0 ∈ X i := by
    refine Fin.cases ?_ ?_ i
    · exact H.hzero
    · exact fun _ => hzero
  obtain ⟨l, hd, hn, hk, hsize⟩ := seven_early_quotient D H (by omega) X hz hmiss
  let π : ZMod e → ZMod l := ZMod.cast
  have hcount : ((A + B).image π).card + h * (E.image π).card + 2 ≤ l + (h + 1) := by
    simpa only [X, π, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] using hk
  have hv : 0 < (E.image π).card := Finset.card_pos.mpr ⟨π 0, Finset.mem_image_of_mem _ hzero⟩
  have hrank : (E.image π).card ≤ sevenEarlyRank e h l := by
    rw [sevenEarlyRank, ite_eq_right hh₁]
    exact seven_early_word H.hodd hd hh hv H.hcard (hsize 0) hcount
  apply seven_early_rank_le_rate he₀ hd hn
  let i : Fin h := ⟨0, hh⟩
  exact (hsize i.succ).trans (Nat.mul_le_mul_right e hrank)

end Erdos361.Reciprocal
