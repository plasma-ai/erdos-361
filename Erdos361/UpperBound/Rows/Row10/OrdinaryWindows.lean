module

public import Erdos361.Certificates.T1Windows.Cover
public import Erdos361.UpperBound.Rows.Row10.WindowPair
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row10.High
import Erdos361.UpperBound.Rows.Row10.WindowBudget
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Scaled
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The ordinary positive-minimum interval of the order-five row -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row10

open Certificates Certificates.T1Windows

/-- The ordinary strips use at most five conductor orders, and their reference cutoffs
never exceed one half. -/
private theorem strip_bounds {b : Strip} (h : b ∈ strips) :
    b.ceilings.length ≤ 5 ∧ (b.right.val : ℝ) ≤ 1/2 := by
  simp only [strips, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [strip0, strip1, strip2, strip3, strip4, strip5, strip6, strip7,
      strip8, strip9, strip10, strip11, strip12, strip13, strip14, strip15, NQ.val, NQ.den]

/-- Physical window bounds from the gates of an ordinary strip under its conductor exclusions. -/
theorem ordinary_profile_on_strip {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {b : Strip} {p : Plan} (hb : b ∈ strips)
    (hP : StandingProfile U S P a) (hS : ∀ᶠ n in U, 6 ∣ n ∧ 0 < leastPositive (S n))
    (ha : 0 < a) (hplan : Valid b p a s)
    (hno : ∀ ce ∈ b.ceilings.zipIdx, ¬ HasConductor U S (5 + 2*ce.2) (ce.1.val : ℝ)) :
    P b.right.val ≤ (2*(b.left.val : ℝ)-1/4)/5 := by
  obtain ⟨hk, hlen, _, hs, htrim, hgate, hbound⟩ := hplan
  obtain ⟨hsize, hright⟩ := strip_bounds hb
  have hx := leastPositive_actualPeriod hP ha
  have htrim' : 4*s ≤ 1+(2*(p.k : ℝ)-1)*a := by
    simpa [Nat.cast_sub (show 1 ≤ 2*p.k by omega)] using htrim
  have hz (u : ℝ) (hu : u ≤ 0) : windowMass P a u = 0 := by
    unfold windowMass
    rw [Shared.profile_of_nonpos hP.toIsProfile hu,
      Shared.profile_of_nonpos hP.toIsProfile (show u-a ≤ 0 by linarith), sub_self]
  have hsingle (u : ℝ) (hu : u ≤ s) : windowMass P a u ≤ a/2 := by
    by_cases h : 0 ≤ u
    · have := Shared.twoSlots U S P a _ a hP hx u u h h (by linarith)
      linarith
    · rw [hz u (le_of_not_ge h)]
      linarith
  have hpack (u : ℝ) : windowMass P a u ≤ max 0 (u-a) := by
    have h := windowPrefix_packing hP u
    have hnon := Shared.profile_nonneg hP.toIsProfile (u-a)
    unfold windowMass
    linarith
  apply le_trans (windowPlan_bound hP hs p hlen ?_ ?_) hbound
  · rintro ⟨d,j⟩ hj
    change windowMass P a (s - ((p.k : ℝ)-1-j)*a) + windowMass P a (s-(j : ℝ)*a) ≤
      (pairTerm j d).eval a s
    have hjh := List.snd_lt_add_of_mem_zipIdx hj
    have hjl := List.le_snd_of_mem_zipIdx hj
    change (p.k+1)/2 ≤ j at hjl
    change j < (p.k+1)/2+p.pairs.length at hjh
    have hj₁ : (j : ℝ)+1 ≤ p.k := by exact_mod_cast (show j+1 ≤ p.k by omega)
    have hj₂ : (p.k : ℝ) ≤ 2*j := by exact_mod_cast (show p.k ≤ 2*j by omega)
    let u := s-(j : ℝ)*a
    let v := s-((p.k : ℝ)-1-j)*a
    have huv : u ≤ v := by
      dsimp [u,v]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hj₂) ha.le, ha.le]
    have hvs : v ≤ s := by
      dsimp [v]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hj₁) ha.le]
    have hbud : 2*(u+v) ≤ 1+a := by dsimp [u,v]; linarith only [htrim']
    by_cases hd : d = 0
    · subst d
      have h := add_le_add (hsingle v hvs) (hpack u)
      simpa [pairTerm, Term.eval, NQ.val_ofFrac, u,v, Nat.cast_add, add_mul, sub_sub, add_assoc,
        one_mul, div_eq_mul_inv, mul_comm, mul_add] using h
    · obtain ⟨⟨h5, _,hdMax⟩, gates⟩ := hgate (d,j) hj hd
      change 5 ≤ d at h5
      change d ≤ 5+2*b.ceilings.length at hdMax
      have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
      have cRate : ((rate d).val : ℝ) = ((d : ℝ)+1)/(2*d) := by
        simp [rate, NQ.val_ofFrac _ (show 0 < 2*d by omega)]
      simp only [pairTerm, hd, ↓reduceIte, Term.eval, Option.elim_none, add_zero, cRate]
      change windowMass P a v + windowMass P a u ≤ _
      by_cases hu : 0 ≤ u
      · rw [add_comm]
        apply window_pair_cap hP hS ha hu huv hbud h5 (by omega)
        intro e he he5 hed H
        let i := (e-5)/2
        have hei : 5+2*i=e := by obtain ⟨m,hm⟩ := he; dsimp [i]; omega
        have hi : i < b.ceilings.length := by omega
        let C := b.ceilings[i]
        have hce : (C,i) ∈ b.ceilings.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (by simp [C])
        have hg := gates (C,i) hce (by simpa only [hei] using hed)
        change (gateLeft (5+2*i) d : ℝ)*s ≤ (gateRight j (5+2*i) d : ℝ)*a + 2*d*(C.val : ℝ) at hg
        rw [hei] at hg
        simp only [gateLeft, gateRight, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hg
        have hthreshold : (copies e d : ℝ)*(u - (d+(e : ℝ))/(2*d)*a) ≤ C.val := by
          apply le_of_mul_le_mul_left (a := 2*(d : ℝ)) _ (by positivity)
          dsimp [u]
          field_simp
          nlinarith only [hg]
        apply hno (C,i) hce
        intro θ hθ
        simpa only [hei] using H θ (hthreshold.trans_lt hθ)
      · rw [hz u (le_of_not_ge hu), add_zero]
        apply (hsingle v hvs).trans
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 2*(d : ℝ))]
        linarith
  · intro ho
    let j := p.k / 2
    have hkj : p.k = 2*j+1 := by dsimp [j]; omega
    have hkj' : (p.k : ℝ) = 2*(j : ℝ)+1 := by exact_mod_cast hkj
    let u := s-(j : ℝ)*a
    have hu : 4*u ≤ 1+a := by dsimp [u]; nlinarith only [htrim', congrArg (· * a) hkj']
    cases hp : p.centralPacking
    · change windowMass P a u ≤ 2*a/7
      by_cases h : 0 ≤ u
      · exact window_self_cap hP hS ha h hu
      · rw [hz u (le_of_not_ge h)]
        linarith
    · change windowMass P a u ≤ max 0 (s-((j : ℝ)+1)*a)
      convert hpack u using 2
      dsimp [u]
      ring

/-- The ordinary-minimum interval, conditional on the specified conductor exclusions
for each strip at which the actual profile exceeds the benchmark. -/
theorem ordinary_scaled_of_noConductor {c : ℝ} (hl : 9/22 ≤ c) (hr : c ≤ 17/36)
    (hno : ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
      StandingProfile U S P a → (∀ᶠ n in U, 6 ∣ n ∧ 0 < leastPositive (S n)) →
      (2*c-1/4)/5 < P c → ∀ b ∈ strips, (b.left.val : ℝ) ≤ c → c ≤ b.right.val →
      ∀ ce ∈ b.ceilings.zipIdx, ¬ HasConductor U S (5+2*ce.2) (ce.1.val : ℝ)) :
    ScaledPrefixBound 6 c (2/5*c-1/20) (1/100) (2/25) := by
  apply Shared.scaledPrefixBound_of_profiles
  intro U S P a hP hS _ ha ha' hex
  have he : (2*c-1/4)/5 < P c := by linarith
  rcases ordinary_cover hl hr ha ha' with ⟨hc,haL⟩ | ⟨b,hb,hlo,hhi,p,s,hp⟩
  · exact (not_lt_of_ge ((row10_high_lower_scaled hl hc).profile_le hP hS haL (by linarith))) hex
  · have h := ordinary_profile_on_strip hb hP hS (by linarith : 0 < a) hp
      (hno U S P a hP hS he b hb hlo hhi)
    have hmono := Shared.profile_monotone hP.toIsProfile hhi
    linarith

end Erdos361.Row10
