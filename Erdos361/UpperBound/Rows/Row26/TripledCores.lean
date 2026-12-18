module

public import Erdos361.UpperBound.Rows.Row26.TripledPair
public import Erdos361.Certificates.T6TripledWidths.CoreCoverage
import Erdos361.Certificates.T6TripledWidths.Coverage19
import Erdos361.Certificates.T6TripledWidths.Search32
import Erdos361.Certificates.T6TripledWidths.Search36
import Erdos361.Certificates.T6TripledWidths.Search38
import Erdos361.Certificates.T6TripledWidths.SearchPrime
import Erdos361.Certificates.T6TripledWidths.SearchSmall
import Erdos361.UpperBound.Rows.Row20.ShortTripledSearch
import Erdos361.UpperBound.Rows.T6.PrimeCoverage

/-!
# Row 26: the cores of a violating tripled pair

At every order of
`tripledOrders`, a core `C ∋ 0` of `⌊(e + 1)/3⌋` labels whose aperiodic triple sums omit the
class `b` of a multiple of `4620` is carried by a unit to one of T6's known keys. A first unit
takes `b` to a searched target (`b` is a nonzero multiple of `gcd(4620, e)`), and T6's searches
at the same orders and ranks (`coreSearch`, `cover19`) or Vosper's progressions at `41` and `47`
(`T6.prime_progression_mem_knownKeys`) list the core. The parity orders `26` and `38` and the
Vosper orders `17, 23, 29` are searched directly.
-/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Row26

open Shared Certificates.T6TripledWidths Row20.TripledPrime

/-- The conclusion of the core cover: a unit carries the core and its target to a known key. -/
def CoreListed (e : ℕ) (C : Finset (ZMod e)) (b : ZMod e) : Prop :=
  ∃ key ∈ knownKeys, ∃ w : ℕ, key.order = e ∧ IsUnit (w : ZMod e) ∧ (key.target : ZMod e) = w * b ∧
    key.support.toFinset.image (Nat.cast : ℕ → ZMod e) = C.image ((w : ZMod e) * ·)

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

/-- The target of a core is nonzero. -/
private theorem target_ne_zero {e : ℕ} {C : Finset (ZMod e)} {b : ZMod e} (hzero : 0 ∈ C)
    (hmiss : b ∉ C + C + C) : b ≠ 0 := by
  rintro rfl
  have hz : (0 : ZMod e) ∈ C + C := Finset.mem_add.mpr ⟨0, hzero, 0, hzero, zero_add _⟩
  exact hmiss (Finset.mem_add.mpr ⟨0, hz, 0, hzero, zero_add _⟩)

/-- A core whose target a unit carries to a searched representative is listed. -/
private theorem listed_of_search {e k : ℕ} [NeZero e] {reps : List ℕ}
    (hcovered : targetsCovered 4620 e reps = true)
    (hsearch : ∀ t ∈ reps, t < e ∧ coreSearch e t k = true)
    {C : Finset (ZMod e)} {b : ZMod e} (hcard : C.card = k + 1) (hzero : 0 ∈ C)
    (hmiss : b ∉ C + C + C) (haper : Aperiodic (C + C + C)) {n : ℕ} (hn : 4620 ∣ n)
    (hnb : (n : ZMod e) = b) : CoreListed e C b := by
  obtain ⟨w₀, t, ht, hw₀, hwb⟩ := exists_unit_rep hcovered hn (target_ne_zero hzero hmiss) hnb
  obtain ⟨hlt, hcore⟩ := hsearch t ht
  let ψ : ZMod e →+ ZMod e := AddMonoidHom.mulLeft (w₀ : ZMod e)
  have hinj : Function.Injective ψ := fun _ _ h => hw₀.mul_left_cancel h
  let C₁ := C.image ψ
  have hcard₁ : C₁.card = k + 1 := (Finset.card_image_of_injective _ hinj).trans hcard
  have hzero₁ : 0 ∈ C₁ := Finset.mem_image.mpr ⟨0, hzero, map_zero ψ⟩
  have htriple : C₁ + C₁ + C₁ = (C + C + C).image ψ := by
    rw [Finset.image_add, Finset.image_add]
  have hmiss₁ : (t : ZMod e) ∉ C₁ + C₁ + C₁ := by
    rw [htriple, ← hwb]
    intro h
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp h
    exact hmiss (hinj he ▸ hx)
  have haper₁ : ∀ g : ZMod e, g +ᵥ (C₁ + C₁ + C₁) = C₁ + C₁ + C₁ → g = 0 := by
    rw [htriple]
    exact aperiodic_image_unit hw₀ haper
  obtain ⟨c, hc, w, ho, hw, htgt, hsupp⟩ := coverSearch hcore hlt hcard₁ hzero₁ hmiss₁ haper₁
  refine ⟨c, hc, ((w : ZMod e) * w₀).val, ho, ?_, ?_, ?_⟩
  · rw [ZMod.natCast_zmod_val]
    exact hw.mul hw₀
  · rw [ZMod.natCast_zmod_val, htgt, ← hwb, mul_assoc]
  · rw [hsupp, ZMod.natCast_zmod_val, Finset.image_image]
    apply congrArg (fun f : ZMod e → ZMod e => C.image f)
    funext z
    change (w : ZMod e) * ((w₀ : ZMod e) * z) = (w : ZMod e) * w₀ * z
    rw [mul_assoc]

/-- A list of residues of unit multiples of a core is the image of the core under the unit. -/
private theorem image_cast_of_val {e : ℕ} [NeZero e] {l : List ℕ} {C : Finset (ZMod e)}
    {u : ZMod e} (hl : l.toFinset = C.image (fun x => (u * x).val)) :
    l.toFinset.image (Nat.cast : ℕ → ZMod e) = C.image ((u.val : ZMod e) * ·) := by
  rw [hl, Finset.image_image, ZMod.natCast_zmod_val]
  apply congrArg (fun f : ZMod e → ZMod e => C.image f)
  funext z
  simp only [Function.comp_apply, ZMod.natCast_zmod_val]

/-- A Vosper progression core of prime order is listed. -/
private theorem listed_of_progression {p : ℕ} (hp : p.Prime) (hp' : p ∈ T6.primeProgressionOrders)
    {C : Finset (ZMod p)} {b : ZMod p} (hcard : C.card = (p + 1) / 3)
    (hsize : 2 ≤ (p + 1) / 3 ∧ p + 1 = 3 * ((p + 1) / 3)) (hzero : 0 ∈ C)
    (hmiss : b ∉ C + C + C) : CoreListed p C b := by
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨u, c, hu, hc, ho, ht, hs⟩ := T6.prime_progression_mem_knownKeys hp hp' hzero
    (by rw [hcard]; exact hsize.1) (by rw [hcard]; exact hsize.2) hmiss
  exact ⟨c, hc, u.val, ho, by rwa [ZMod.natCast_zmod_val], by rw [ZMod.natCast_zmod_val, ht],
    image_cast_of_val hs⟩

/-- **Listed cores.** At every listed order, a core of `⌊(e + 1)/3⌋` labels containing zero
whose aperiodic triple sums omit the class of a multiple of `4620` is carried by a unit, with
its target, to one of T6's known keys. -/
theorem core_listed {e : ℕ} (he : e ∈ tripledOrders) {C : Finset (ZMod e)} {b : ZMod e}
    (hcard : C.card = (e + 1) / 3) (hzero : 0 ∈ C) (hmiss : b ∉ C + C + C)
    (haper : Aperiodic (C + C + C)) {n : ℕ} (hn : 4620 ∣ n) (hnb : (n : ZMod e) = b) :
    CoreListed e C b := by
  simp only [tripledOrders, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact listed_of_search (reps := [1]) (k := 3) (by decide)
      (fun t ht => by rw [List.mem_singleton.mp ht]; exact ⟨by decide, coreSearch13_1⟩)
      hcard hzero hmiss haper hn hnb
  · exact listed_of_search (reps := [4, 8]) (k := 4) (by decide)
      (fun t ht => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl
        exacts [⟨by decide, coreSearch16_4⟩, ⟨by decide, coreSearch16_8⟩])
      hcard hzero hmiss haper hn hnb
  · exact listed_of_search (reps := [1]) (k := 5) (by decide)
      (fun t ht => by rw [List.mem_singleton.mp ht]; exact ⟨by decide, coreSearch17_1⟩)
      hcard hzero hmiss haper hn hnb
  · exact listed_of_search (reps := [6]) (k := 5) (by decide)
      (fun t ht => by rw [List.mem_singleton.mp ht]; exact ⟨by decide, coreSearch18_6⟩)
      hcard hzero hmiss haper hn hnb
  · have hb := target_ne_zero hzero hmiss
    obtain ⟨l, hl, hkey⟩ := cover19 hcard hzero hb hmiss
    have hinv : b⁻¹ * b = 1 := by
      have h : ∀ x : ZMod 19, x ≠ 0 → x⁻¹ * x = 1 := by decide +kernel
      exact h b hb
    refine ⟨⟨19, 1, l⟩, hkey, (b⁻¹).val, rfl, ?_, ?_, image_cast_of_val hl⟩
    · rw [ZMod.natCast_zmod_val]
      exact IsUnit.of_mul_eq_one _ hinv
    · rw [ZMod.natCast_zmod_val, Nat.cast_one, hinv]
  · exact listed_of_search (reps := [1]) (k := 7) (by decide)
      (fun t ht => by rw [List.mem_singleton.mp ht]; exact ⟨by decide, coreSearch23_1⟩)
      hcard hzero hmiss haper hn hnb
  · exact listed_of_search (reps := [12]) (k := 7) (by decide)
      (fun t ht => by rw [List.mem_singleton.mp ht]; exact ⟨by decide, coreSearch24_12⟩)
      hcard hzero hmiss haper hn hnb
  · exact listed_of_search (reps := [2]) (k := 8) (by decide)
      (fun t ht => by rw [List.mem_singleton.mp ht]; exact ⟨by decide, coreSearch26_2⟩)
      hcard hzero hmiss haper hn hnb
  · exact listed_of_search (reps := [1]) (k := 9) (by decide)
      (fun t ht => by rw [List.mem_singleton.mp ht]; exact ⟨by decide, coreSearch29_1⟩)
      hcard hzero hmiss haper hn hnb
  · exact listed_of_search (reps := [4, 8, 16]) (k := 10) (by decide)
      (fun t ht => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl
        exacts [⟨by decide, coreSearch32_4⟩, ⟨by decide, coreSearch32_8⟩,
          ⟨by decide, coreSearch32_16⟩])
      hcard hzero hmiss haper hn hnb
  · exact listed_of_search (reps := [12]) (k := 11) (by decide)
      (fun t ht => by rw [List.mem_singleton.mp ht]; exact ⟨by decide, coreSearch36_12⟩)
      hcard hzero hmiss haper hn hnb
  · exact listed_of_search (reps := [2]) (k := 12) (by decide)
      (fun t ht => by rw [List.mem_singleton.mp ht]; exact ⟨by decide, coreSearch38_2⟩)
      hcard hzero hmiss haper hn hnb
  · exact listed_of_progression (by decide) (by decide) hcard (by decide) hzero hmiss
  · exact listed_of_progression (by decide) (by decide) hcard (by decide) hzero hmiss

/-- The saturated order-25 core of the full rated comparison is listed. -/
theorem core_listed_25 {C : Finset (ZMod 25)} {b : ZMod 25}
    (hcard : C.card = 8) (hzero : 0 ∈ C) (hmiss : b ∉ C + C + C)
    (haper : Aperiodic (C + C + C)) {n : ℕ} (hn : 4620 ∣ n) (hb : (n : ZMod 25) = b) :
    CoreListed 25 C b :=
  listed_of_search (k := 7) (reps := [5]) (by decide +kernel)
    (by simpa only [List.mem_singleton, forall_eq] using
      (⟨by decide, coreSearch25_5⟩ : 5 < 25 ∧ coreSearch 25 5 7 = true))
    hcard hzero hmiss haper hn hb

/-- **The core of an actual pair is listed.** Outside order eight, the core of an actual pair
on multiples of `4620` is carried by a unit, with its target, to one of T6's known keys. -/
theorem TripledPair.core_listed {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t u : ℝ} {e : ℕ} (Q : TripledPair U S P a t u e) (he : e ≠ 8)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) :
    CoreListed e (Q.leftLabels + Q.rightLabels) Q.target := by
  obtain ⟨hord, hcard, -⟩ := Q.saturated he
  obtain ⟨n, hn, hlab⟩ := (hclass.and Q.labels).exists
  have hzero : (0 : ZMod e) ∈ Q.leftLabels + Q.rightLabels :=
    Finset.mem_add.mpr ⟨0, Q.left_zero, 0, Q.right_zero, zero_add _⟩
  exact Row26.core_listed hord hcard hzero Q.omits Q.aperiodic hn hlab.2.1

end Erdos361.Row26
