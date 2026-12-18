module

public import Erdos361.UpperBound.Rows.Row20.ShortTripledPrime
public import Erdos361.Certificates.T6TripledWidths.TripleSearch

import Erdos361.UpperBound.Anchors.A15.TripledHeights
import Mathlib.Tactic.Ring

/-! # Width rows for searched tripled cores of any order

At a composite order the target need not be a unit. A unit first carries the target to a
searched representative. The search then sends the core, or its triple sums would be
periodic, to a listed key by a second unit. Their product transports every tail.
-/

@[expose] public section

open Filter
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.Row20.TripledPrime

open Shared A15 T6 Erdos361.Certificates.T6TripledWidths

private theorem aperiodic_image_unit {d : ℕ} {u : ZMod d} (hu : IsUnit u) {X : Finset (ZMod d)}
    (hX : Aperiodic X) : Aperiodic (X.image (u * ·)) := by
  intro g hg
  obtain ⟨v, hv⟩ : ∃ v : ZMod d, v * u = 1 := ⟨↑hu.unit⁻¹, hu.unit.inv_mul⟩
  have hinj : Function.Injective (u * ·) := fun _ _ h => hu.mul_left_cancel h
  have hshift : (v * g) +ᵥ X = X := by
    apply Finset.image_injective hinj
    change ((v * g) +ᵥ X).image (u * ·) = X.image (u * ·)
    conv_rhs => rw [← hg]
    simp only [← Finset.image_vadd, Finset.image_image]
    apply congrArg (fun f : ZMod d → ZMod d => X.image f)
    funext x
    simp only [Function.comp_apply, vadd_eq_add]
    rw [mul_add, ← mul_assoc, mul_comm u v, hv, one_mul]
  calc
    g = (u * v) * g := by rw [mul_comm u v, hv, one_mul]
    _ = 0 := by rw [mul_assoc, hX _ hshift, mul_zero]

/-- A core whose target a unit carries to a searched representative satisfies the checked
width bounds of its order, in tables listing every known key of the order. -/
theorem profile_le_of_searched_core {d k t w₀ : ℕ} [NeZero d] {H : ℕ → ℚ} {F : ℚ} {T : WidthTables}
    {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (hF : (F : ℝ) ≤ a) (hF₀ : 0 ≤ F) (haU : a ≤ highStart)
    (hT : T.OK) (hkeys : ∀ key ∈ knownKeys, key.order = d → key ∈ T.keys)
    (checks : WidthChecksOn F T d H) (hH₀ : ∀ k : ℕ, 0 < k → 0 ≤ (H k : ℝ))
    (hH : anchor ≤ (H 1 : ℝ)) (hH₁ : (H 1 : ℝ) + 2 * anchor < 1) (hH₂ : (H 2 : ℝ) + anchor < 1)
    (hsearch : coreSearch d t k = true) (ht : t < d) (hw₀ : IsUnit (w₀ : ZMod d))
    {C : Finset (ZMod d)} {b : ZMod d} (hcard : C.card = k + 1) (hzero : 0 ∈ C)
    (hmiss : b ∉ C + C + C) (haper : Aperiodic (C + C + C)) (hwb : (w₀ : ZMod d) * b = t)
    (hbEvent : ∀ᶠ n : ℕ in U, (n : ZMod d) = b)
    (hraw : ∀ j : ℕ, 0 < j → ∀ r ∈ sumFinset (fun _ : Fin j => C),
      ProfileTail U S (1 : ZMod d) r (H j : ℝ)) : P anchor ≤ benchmark := by
  classical
  let ψ : ZMod d →+ ZMod d := AddMonoidHom.mulLeft (w₀ : ZMod d)
  have hinj : Function.Injective ψ := fun _ _ h => hw₀.mul_left_cancel h
  let C₁ := C.image ψ
  have hcard₁ : C₁.card = k + 1 := (Finset.card_image_of_injective _ hinj).trans hcard
  have hzero₁ : 0 ∈ C₁ := Finset.mem_image.mpr ⟨0, hzero, map_zero ψ⟩
  have htriple : C₁ + C₁ + C₁ = (C + C + C).image ψ := by
    rw [Finset.image_add, Finset.image_add]
  have hmiss₁ : (t : ZMod d) ∉ C₁ + C₁ + C₁ := by
    rw [htriple, ← hwb]
    intro h
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp h
    exact hmiss (hinj he ▸ hx)
  have haper₁ : ∀ g : ZMod d, g +ᵥ (C₁ + C₁ + C₁) = C₁ + C₁ + C₁ → g = 0 := by
    rw [htriple]
    exact aperiodic_image_unit hw₀ haper
  obtain ⟨c, hc, w, ho, hw, htgt, hsupp⟩ := coverSearch hsearch ht hcard₁ hzero₁ hmiss₁ haper₁
  have hU : IsUnit ((w : ZMod d) * w₀) := hw.mul hw₀
  let φ : ZMod d →+ ZMod d := AddMonoidHom.mulLeft ((w : ZMod d) * w₀)
  let v := ((w : ZMod d) * w₀).val
  have hv : (v : ZMod d) = (w : ZMod d) * w₀ := ZMod.natCast_zmod_val _
  have hC : coreSet d c.support = C.image φ := by
    rw [coreSet, hsupp, Finset.image_image]
    apply congrArg (fun f : ZMod d → ZMod d => C.image f)
    funext z
    change (w : ZMod d) * ((w₀ : ZMod d) * z) = (w : ZMod d) * w₀ * z
    rw [mul_assoc]
  have hkey : (⟨d, c.target, c.support⟩ : CoreKey) ∈ T.keys := by
    rw [← ho]
    exact hkeys _ hc ho
  have hb₀ : (c.target : ZMod d) ≠ 0 := by
    intro h
    have hb : b = 0 := hU.mul_left_cancel (by rw [mul_zero, mul_assoc, hwb, ← htgt, h])
    have hz : (0 : ZMod d) ∈ C + C := Finset.mem_add.mpr ⟨0, hzero, 0, hzero, zero_add _⟩
    exact hmiss (hb ▸ Finset.mem_add.mpr ⟨0, hz, 0, hzero, zero_add _⟩)
  have hC₀ : 0 ∈ coreSet d c.support := by
    rw [hC]
    exact Finset.mem_image.mpr ⟨0, hzero, map_zero φ⟩
  have hnorm : ∀ᶠ n : ℕ in U, (v : ZMod d) * (n : ZMod d) = c.target :=
    hbEvent.mono fun _ hn => by rw [hv, hn, htgt, ← hwb, mul_assoc]
  have hTail (j : ℕ) (hj : 0 < j) (r : ZMod d) (hr : r ∈ sumFinset (fun _ : Fin j => coreSet d c.support)) :
      ProfileTail U S (v : ZMod d) r (H j : ℝ) := by
    have hImage : (sumFinset (fun _ : Fin j => C)).image φ = sumFinset (fun _ : Fin j => coreSet d c.support) := by
      rw [OpenMathAgents.image_sumFinset φ, hC]
    obtain ⟨q, hq, hqr⟩ := Finset.mem_image.mp (hImage.symm ▸ hr)
    apply (hraw j hj q hq).transport le_rfl
    intro z hz
    rw [one_mul]
    apply hU.mul_left_cancel
    rw [hv] at hz
    exact hz.trans hqr.symm
  exact profile_le_of_table_core hP hF hF₀ haU hT checks hH₀ hH hH₁ hH₂ hkey hb₀ hC₀ (hv ▸ hU) hnorm hTail

/-- Whether a unit carries every nonzero multiple of the common divisor of the class
modulus and the order to one of the representatives. -/
def targetsCovered (m e : ℕ) (reps : List ℕ) : Bool :=
  (List.range e).all fun s => s % Nat.gcd m e != 0 || s == 0 ||
    (List.range e).any fun w => Nat.gcd w e == 1 && reps.contains (w * s % e)

private theorem exists_unit_rep {m e : ℕ} [NeZero e] {reps : List ℕ}
    (hcheck : targetsCovered m e reps = true) {n : ℕ} (hn : m ∣ n) {b : ZMod e} (hb : b ≠ 0)
    (hnb : (n : ZMod e) = b) : ∃ w t : ℕ, t ∈ reps ∧ IsUnit (w : ZMod e) ∧ (w : ZMod e) * b = t := by
  have hs : b.val < e := ZMod.val_lt b
  have hbs : ((b.val : ℕ) : ZMod e) = b := ZMod.natCast_zmod_val b
  have hdvd : Nat.gcd m e ∣ b.val := by
    rw [← hnb, ZMod.val_natCast]
    exact (Nat.dvd_mod_iff (Nat.gcd_dvd_right m e)).mpr ((Nat.gcd_dvd_left m e).trans hn)
  have hs₀ : b.val ≠ 0 := fun h => hb (by rw [← hbs, h, Nat.cast_zero])
  have h := List.all_eq_true.mp hcheck b.val (List.mem_range.mpr hs)
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, List.any_eq_true, List.mem_range,
    Bool.and_eq_true, List.contains_iff_mem] at h
  rcases h with (h | h) | ⟨w, -, hw, ht⟩
  · exact (h (Nat.mod_eq_zero_of_dvd hdvd)).elim
  · exact (hs₀ h).elim
  · refine ⟨w, w * b.val % e, ht, (ZMod.isUnit_iff_coprime w e).mpr hw, ?_⟩
    rw [ZMod.natCast_mod, Nat.cast_mul, hbs]

/-- A core on a class of multiples whose targets are covered by searched representatives
satisfies the checked width bounds of its order, in tables listing every known key of the
order. -/
theorem profile_le_of_covered_table_core {m e k : ℕ} [NeZero e] {H : ℕ → ℚ} {F : ℚ} {T : WidthTables}
    {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (hF : (F : ℝ) ≤ a) (hF₀ : 0 ≤ F) (haU : a ≤ highStart)
    (hT : T.OK) (hkeys : ∀ key ∈ knownKeys, key.order = e → key ∈ T.keys)
    (checks : WidthChecksOn F T e H) (hH₀ : ∀ k : ℕ, 0 < k → 0 ≤ (H k : ℝ))
    (hH : anchor ≤ (H 1 : ℝ)) (hH₁ : (H 1 : ℝ) + 2 * anchor < 1) (hH₂ : (H 2 : ℝ) + anchor < 1)
    {reps : List ℕ} (hcovered : targetsCovered m e reps = true)
    (hsearch : ∀ t ∈ reps, t < e ∧ coreSearch e t k = true)
    {C : Finset (ZMod e)} {b : ZMod e} (hcard : C.card = k + 1) (hzero : 0 ∈ C)
    (hmiss : b ∉ C + C + C) (haper : Aperiodic (C + C + C)) (hclass : ∀ᶠ n : ℕ in U, m ∣ n)
    (hbEvent : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (hraw : ∀ j : ℕ, 0 < j → ∀ r ∈ sumFinset (fun _ : Fin j => C),
      ProfileTail U S (1 : ZMod e) r (H j : ℝ)) : P anchor ≤ benchmark := by
  have hz : (0 : ZMod e) ∈ C + C := Finset.mem_add.mpr ⟨0, hzero, 0, hzero, zero_add _⟩
  have hb : b ≠ 0 := by
    rintro rfl
    exact hmiss (Finset.mem_add.mpr ⟨0, hz, 0, hzero, zero_add _⟩)
  obtain ⟨n, hn, hnb⟩ := (hclass.and hbEvent).exists
  obtain ⟨w₀, t₀, ht₀, hw₀, hwb⟩ := exists_unit_rep hcovered hn hb hnb
  obtain ⟨hlt, hcore⟩ := hsearch t₀ ht₀
  exact profile_le_of_searched_core hP hF hF₀ haU hT hkeys checks hH₀ hH hH₁ hH₂ hcore hlt hw₀ hcard hzero
    hmiss haper hwb hbEvent hraw

/-- A core on a class of multiples whose targets are covered by searched representatives
satisfies the checked width bounds of its order in the ramp tables. -/
theorem profile_le_of_covered_core {m e k : ℕ} [NeZero e] {H : ℕ → ℚ}
    {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (ha : shortStart ≤ a) (haU : a ≤ highStart)
    (checks : WidthChecks e H) (hH₀ : ∀ k : ℕ, 0 < k → 0 ≤ (H k : ℝ))
    (hH : anchor ≤ (H 1 : ℝ)) (hH₁ : (H 1 : ℝ) + 2 * anchor < 1) (hH₂ : (H 2 : ℝ) + anchor < 1)
    {reps : List ℕ} (hcovered : targetsCovered m e reps = true)
    (hsearch : ∀ t ∈ reps, t < e ∧ coreSearch e t k = true)
    {C : Finset (ZMod e)} {b : ZMod e} (hcard : C.card = k + 1) (hzero : 0 ∈ C)
    (hmiss : b ∉ C + C + C) (haper : Aperiodic (C + C + C)) (hclass : ∀ᶠ n : ℕ in U, m ∣ n)
    (hbEvent : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (hraw : ∀ j : ℕ, 0 < j → ∀ r ∈ sumFinset (fun _ : Fin j => C),
      ProfileTail U S (1 : ZMod e) r (H j : ℝ)) : P anchor ≤ benchmark :=
  profile_le_of_covered_table_core hP (by simpa [scaleFloor, shortStart] using ha) (by norm_num [scaleFloor])
    haU globalTables_ok (fun _ hk _ => globalTables_keys ▸ hk) checks hH₀ hH hH₁ hH₂ hcovered hsearch hcard
    hzero hmiss haper hclass hbEvent hraw

end Erdos361.Row20.TripledPrime
