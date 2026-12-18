module

public import Erdos361.UpperBound.Rows.Row2.PureRanks
public import Erdos361.UpperBound.Rows.Row21.PureEightData
import Erdos361.UpperBound.Anchors.A15.PureTails
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The actual quotients of the short eighth power on multiples of 420 -/

@[expose] public section

open Filter Topology
open OpenMathAgents (sumFinset mem_sumFinset_iff)

namespace Erdos361.Row21

open A15 Shared Certificates.A15Powers Certificates.Row21Eight

private theorem eightRanks : ∀ (e : Fin 35) (r : Fin 6), ¬ e.val ∣ 420 →
    e.val < 7 * r.val → 8 * r.val + 3 ≤ e.val + 8 →
    (e.val % 2 = 0 → 8 * r.val + 4 ≤ e.val + 8) →
    (e.val = 11 ∧ r.val = 2) ∨ (e.val = 13 ∧ r.val = 2) ∨ (e.val = 19 ∧ r.val = 3) ∨ (e.val = 27 ∧ r.val = 4) := by
  decide +kernel

/-- A fixed pure-eight violation has one of the four exceptional orders and
retains the aperiodic image and the pullback of the actual finite word. -/
def FixedEightQuotient (S : AddSubmonoid ℕ) (n x e T : ℕ) : Prop :=
  let R := rowResidues S x T
  let Q := R.image (ZMod.cast : ZMod x → ZMod e)
  let W := sumFinset (fun _ : Fin 8 => Q)
  0 < e ∧ e ∣ x ∧ (n : ZMod e) ∉ W ∧ Aperiodic W ∧
    (∀ r : ZMod x, r ∈ sumFinset (fun _ : Fin 8 => R) ↔ (r.cast : ZMod e) ∈ W) ∧
    ((e = 11 ∧ Q.card = 2) ∨ (e = 13 ∧ Q.card = 2) ∨ (e = 19 ∧ Q.card = 3) ∨ (e = 27 ∧ Q.card = 4))

/-- The pure-eight rank test excludes every order other than 11, 13, 19 and 27
at a strict `1/7` violation on the fixed arithmetic class. -/
theorem exists_fixedEightQuotient {S : AddSubmonoid ℕ} {n x T : ℕ} (hn : n ∉ S) (hclass : 420 ∣ n)
    (hx : x ∈ S) (hx₀ : 0 < x) (hbudget : 8 * T + 1 ≤ n + x)
    (hstrict : x < 7 * (rowResidues S x T).card) : ∃ e, FixedEightQuotient S n x e T := by
  obtain ⟨e, he, hex, heD, hmiss, haper, hpre, hcap, ho, hep⟩ :=
    Row2.exists_even_power_quotient (h := 4) (by decide) hn hclass
      (even_iff_two_dvd.mpr ((by decide : 2 ∣ 420).trans hclass)) hx hx₀ hbudget
  let r := ((rowResidues S x T).image (ZMod.cast : ZMod x → ZMod e)).card
  have hrank : e < 7 * r := Nat.lt_of_mul_lt_mul_right (a := x) (calc
    e * x = x * e := Nat.mul_comm _ _
    _ < (7 * (rowResidues S x T).card) * e := Nat.mul_lt_mul_of_pos_right hstrict he
    _ = 7 * ((rowResidues S x T).card * e) := Nat.mul_assoc _ _ _
    _ ≤ 7 * (r * x) := Nat.mul_le_mul_left 7 hcap
    _ = _ := (Nat.mul_assoc _ _ _).symm)
  have ho' : 8 * r + 3 ≤ e + 8 := by dsimp [r]; omega
  have he' (h : e % 2 = 0) : 8 * r + 4 ≤ e + 8 := by
    have h₂ := hep (even_iff_two_dvd.mpr (Nat.dvd_of_mod_eq_zero h))
    dsimp [r]
    omega
  exact ⟨e, he, hex, hmiss, haper, hpre, eightRanks ⟨e, by omega⟩ ⟨r, by omega⟩ heD hrank ho' he'⟩

private theorem fixedEight_order {S : AddSubmonoid ℕ} {n x e T : ℕ}
    (h : FixedEightQuotient S n x e T) : e = 11 ∨ e = 13 ∨ e = 19 ∨ e = 27 := by
  obtain ⟨-, -, -, -, -, h⟩ := h
  exact h.imp And.left (Or.imp And.left (Or.imp And.left And.left))

/-- Extract a fixed exceptional quotient from a physical eightfold excess. -/
theorem exists_fixedEight_of_excess {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a t : ℝ}
    (hP : StandingProfile U S P a) (hclass : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (ha : 0 < a) (ht : 0 ≤ t) (hbudget : 8 * t ≤ 1 + a) (hviol : a / 7 < windowMass P a t) :
    ∃ (e : ℕ) (T : ℕ → ℕ), (e = 11 ∨ e = 13 ∨ e = 19 ∨ e = 27) ∧ Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t) ∧
      Tendsto (fun n => ((rowResidues (S n) (leastPositive (S n)) (T n)).card : ℝ) / n)
        U (𝓝 (windowMass P a t)) ∧ ∀ᶠ n in U, FixedEightQuotient (S n) n (leastPositive (S n)) e (T n) := by
  let x := fun n => leastPositive (S n)
  have hx := Row2.minimumPeriod hP (hclass.mono fun _ hn => hn.2) ha
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hP.le_atTop (Eventually.of_forall fun n => by simp)
  obtain ⟨T, -, hT, hb, hord, hmass⟩ := inwardTrim U S P x a (fun n => n) 1 8
    (fun _ => t) hP.toIsProfile hx hone (by linarith only [ha]) (fun _ => ht)
    (by simpa [Finset.sum_const, nsmul_eq_mul] using hbudget)
  let good (n e : ℕ) := FixedEightQuotient (S n) n (x n) e (T 0 n)
  have hstrict := ((hmass 0).const_mul 7).sub hx.tendsto
  have hpos : 0 < 7 * windowMass P a t - a := by linarith only [hviol]
  have hev : ∀ᶠ n in U, ∃ e, good n e := by
    filter_upwards [hP.omits, hx.mem, hclass, hb, hstrict.eventually (lt_mem_nhds hpos),
      hP.le_atTop (eventually_gt_atTop 0)] with n hn hxmem hc hbud hratio hn₀
    have hs (i : Fin 8) : T i n = T 0 n := le_antisymm (hord i 0 le_rfl n) (hord 0 i le_rfl n)
    simp only [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hbud
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn₀
    have h := sub_pos.mp hratio
    rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hn'] at h
    exact exists_fixedEightQuotient hn hc.1 hxmem hc.2 hbud (by exact_mod_cast h)
  classical
  let eₙ (n : ℕ) : ℕ := if h : ∃ e, good n e then h.choose else 0
  have he : ∀ᶠ n in U, good n (eₙ n) := by
    filter_upwards [hev] with n hn
    rw [show eₙ n = hn.choose from dite_eq_left hn]
    exact hn.choose_spec
  have heBound : ∀ᶠ n in U, eₙ n ≤ 27 := he.mono fun _ hn => by
    rcases fixedEight_order hn with h | h | h | h <;> omega
  obtain ⟨e, -, hconst⟩ := boundedEventuallyConst U eₙ 27 heBound
  have hgood : ∀ᶠ n in U, good n e := by
    filter_upwards [hconst, he] with n hn h
    simpa only [hn] using h
  exact ⟨e, T 0, fixedEight_order (hgood.exists.choose_spec), hT 0, hmass 0, hgood⟩

/-- Represent the support by a list of distinct residues beginning with zero, after applying a unit. -/
theorem eight_core {e j u b : ℕ} [NeZero e] {Q : Finset (ZMod e)} (hQ₀ : 0 ∈ Q)
    (hcard : Q.card = j) (hu : IsUnit (u : ZMod e))
    (hmiss : ∀ r : ZMod e, (u : ZMod e) * r = b → r ∉ sumFinset (fun _ : Fin 8 => Q)) :
    ∃ C ∈ candidates e j, (∀ c ∈ C, ∃ r ∈ Q, (u : ZMod e) * r = c) ∧ b ∉ power e C 8 := by
  classical
  let R := Q.image fun r => ((u : ZMod e) * r).val
  have hR₀ : 0 ∈ R := Finset.mem_image.mpr ⟨0, hQ₀, by simp⟩
  have hRcard : R.card = j := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => hu.mul_left_cancel (ZMod.val_injective e h)), hcard]
  let xs := (List.range' 1 (e - 1)).filter fun r => decide (r ∈ R)
  have hset : xs.toFinset = R.erase 0 := by
    ext r
    simp only [xs, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
      List.mem_range'_1, Finset.mem_erase]
    have hlt (hr : r ∈ R) : r < e := by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
      exact ZMod.val_lt _
    exact ⟨fun ⟨h, hr⟩ => ⟨by omega, hr⟩, fun ⟨h, hr⟩ => ⟨⟨by omega, by have := hlt hr; omega⟩, hr⟩⟩
  have hxs : xs.length = j - 1 := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_range' (step := 1)).filter _), hset,
      Finset.card_erase_of_mem hR₀, hRcard]
  have hmem : 0 :: xs ∈ candidates e j := by
    exact List.mem_map.mpr ⟨xs, List.mem_sublistsLen.mpr ⟨List.filter_sublist, hxs⟩, rfl⟩
  have hc (c : ℕ) (hc : c ∈ 0 :: xs) : ∃ r ∈ Q, (u : ZMod e) * r = c := by
    have hcR : c ∈ R := by
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hR₀
      · exact Finset.mem_of_mem_erase (hset ▸ List.mem_toFinset.mpr hc)
    obtain ⟨r, hr, hrc⟩ := Finset.mem_image.mp hcR
    exact ⟨r, hr, by rw [← hrc, ZMod.natCast_zmod_val]⟩
  refine ⟨0 :: xs, hmem, hc, ?_⟩
  intro h
  obtain ⟨r, hr, heq⟩ := power_list_lifts hc 8 b h
  exact hmiss r heq hr

end Erdos361.Row21
