module

public import Erdos361.UpperBound.Outer.Bands.CoupledCRT
public import Erdos361.UpperBound.Outer.Rows
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.ModEq

/-! # Joint row projections to two residue moduli -/

@[expose] public section

namespace Erdos361

private theorem card_mod_fiber_le {F : Finset ℕ} {x d : ℕ} (hd : 0 < d) (hdx : d ∣ x)
    (hF : ∀ m ∈ F, m < x) (i : ℕ) : (F.filter fun m => m % d = i).card ≤ x / d := by
  calc
    _ ≤ (Finset.range (x / d)).card := by
      apply Finset.card_le_card_of_injOn (fun m => m / d)
      · intro m hm
        apply Finset.mem_range.mpr
        rw [Nat.div_lt_iff_lt_mul hd, Nat.div_mul_cancel hdx]
        exact hF m (Finset.mem_filter.mp hm).1
      · intro m hm n hn heq
        have hmod : m % d = n % d := (Finset.mem_filter.mp hm).2.trans (Finset.mem_filter.mp hn).2.symm
        change m / d = n / d at heq
        have hm' := Nat.div_add_mod m d
        rw [heq, hmod, Nat.div_add_mod] at hm'
        exact hm'.symm
    _ = _ := Finset.card_range _

/-- Count an arbitrary set of representatives in one common period whose two projections
are contained in prescribed label sets. -/
theorem card_le_crtPairCap_of_lt_lcm {F A B : Finset ℕ} {d₀ d j₀ j : ℕ}
    (hd₀ : 0 < d₀) (hF : ∀ m ∈ F, m < Nat.lcm d₀ d)
    (hA : ∀ z ∈ A, z < d₀) (hB : ∀ z ∈ B, z < d)
    (hproj : ∀ m ∈ F, m % d₀ ∈ A ∧ m % d ∈ B) (hj₀ : A.card ≤ j₀) (hj : B.card ≤ j) :
    F.card ≤ crtPairCap (d₀ / Nat.gcd d₀ d) (d / Nat.gcd d₀ d) j₀ j := by
  classical
  let g := Nat.gcd d₀ d
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hd₀
  have hg₀ : g ∣ d₀ := Nat.gcd_dvd_left ..
  have hgd : g ∣ d := Nat.gcd_dvd_right ..
  let I := Finset.range g
  let fiber (T : Finset ℕ) (i : ℕ) := T.filter fun z => z % g = i
  have partition (T : Finset ℕ) : T.card = ∑ i ∈ I, (fiber T i).card :=
    Finset.card_eq_sum_card_fiberwise fun z _ => Finset.mem_range.mpr (Nat.mod_lt z hg)
  have hcell (i : ℕ) : (fiber F i).card ≤ (fiber A i).card * (fiber B i).card := by
    rw [← Finset.card_product]
    apply Finset.card_le_card_of_injOn (fun m => (m % d₀, m % d))
    · intro m hm
      obtain ⟨hmF, hmi⟩ := Finset.mem_filter.mp hm
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨(hproj m hmF).1, (Nat.mod_mod_of_dvd m hg₀).trans hmi⟩, Finset.mem_filter.mpr
        ⟨(hproj m hmF).2, (Nat.mod_mod_of_dvd m hgd).trans hmi⟩⟩
    · intro m hm n hn heq
      have hl := Nat.mod_lcm (show m ≡ n [MOD d₀] from congrArg Prod.fst heq)
        (show m ≡ n [MOD d] from congrArg Prod.snd heq)
      change m % Nat.lcm d₀ d = n % Nat.lcm d₀ d at hl
      rwa [Nat.mod_eq_of_lt (hF _ (Finset.mem_filter.mp hm).1),
        Nat.mod_eq_of_lt (hF _ (Finset.mem_filter.mp hn).1)] at hl
  rw [partition F]
  refine (Finset.sum_le_sum fun i _ => hcell i).trans (sum_mul_le_crtPairCap I _ _ ?_
    (fun i _ => card_mod_fiber_le hg hg₀ hA i) (fun i _ => card_mod_fiber_le hg hgd hB i)
    ((partition A).symm.le.trans hj₀) ((partition B).symm.le.trans hj))
  · exact Nat.div_pos (Nat.le_of_dvd hd₀ hg₀) hg

open Classical in
/-- A subset of a cyclic row satisfying two fixed projections has at most the packed
number of compatible pairs times the number of common periods. -/
theorem card_le_crtPairCap_of_projections {x d₀ d j₀ j : ℕ} (hx : 0 < x)
    (hd₀ : 0 < d₀) (hd : 0 < d) (h₀x : d₀ ∣ x) (hdx : d ∣ x) (D : Finset (ZMod x))
    (A : Finset (ZMod d₀)) (B : Finset (ZMod d))
    (hproj : ∀ z ∈ D, ZMod.cast z ∈ A ∧ ZMod.cast z ∈ B)
    (hj₀ : A.card ≤ j₀) (hj : B.card ≤ j) :
    D.card ≤ (x / Nat.lcm d₀ d) * crtPairCap (d₀ / Nat.gcd d₀ d) (d / Nat.gcd d₀ d) j₀ j := by
  let : NeZero x := ⟨hx.ne'⟩
  let : NeZero d₀ := ⟨hd₀.ne'⟩
  let : NeZero d := ⟨hd.ne'⟩
  let L := Nat.lcm d₀ d
  have hL : 0 < L := Nat.lcm_pos hd₀ hd
  let N := D.image ZMod.val
  let F := N.image (· % L)
  have val_lt {e : ℕ} [NeZero e] (T : Finset (ZMod e)) : ∀ m ∈ T.image ZMod.val, m < e := by
    rintro _ hm
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hm
    exact ZMod.val_lt z
  have upper := card_le_crtPairCap_of_lt_lcm (F := F) hd₀
    (by intro m hm; obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hm; exact Nat.mod_lt z hL)
    (val_lt A) (val_lt B) (j₀ := j₀) (j := j) (by
      intro m hm
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hv
      rw [Nat.mod_mod_of_dvd _ (Nat.dvd_lcm_left ..), Nat.mod_mod_of_dvd _ (Nat.dvd_lcm_right ..)]
      obtain ⟨ha, hb⟩ := hproj z hz
      constructor
      · exact Finset.mem_image.mpr ⟨ZMod.cast z, ha, by rw [ZMod.cast_eq_val, ZMod.val_natCast]⟩
      · exact Finset.mem_image.mpr ⟨ZMod.cast z, hb, by rw [ZMod.cast_eq_val, ZMod.val_natCast]⟩)
    (Finset.card_image_le.trans hj₀) (Finset.card_image_le.trans hj)
  have hfiber := Finset.card_le_mul_card_image (f := (· % L)) N (x / L)
    (fun i _ => card_mod_fiber_le hL (Nat.lcm_dvd h₀x hdx) (val_lt D) i)
  rw [← Finset.card_image_of_injective D (ZMod.val_injective x)]
  exact hfiber.trans (Nat.mul_le_mul_left _ upper)

open Classical in
/-- A row no higher than two anchor cutoffs meets at most the CRT cap of their
projected ranks in a common period. The same estimate applies when an anchor is
the original top row or the row itself. -/
theorem card_jointRowProjection_le {S : AddSubmonoid ℕ} {x Y Y₀ Y₁ d₀ d j₀ j : ℕ}
    (hd₀ : 0 < d₀) (hd : 0 < d) (h₀x : d₀ ∣ x) (hdx : d ∣ x)
    (hY₀ : Y ≤ Y₀) (hY₁ : Y ≤ Y₁)
    (hj₀ : ((rowResidues S x Y₀).image (ZMod.cast : ZMod x → ZMod d₀)).card ≤ j₀)
    (hj : ((rowResidues S x Y₁).image (ZMod.cast : ZMod x → ZMod d)).card ≤ j) :
    ((rowResidues S x Y).image (ZMod.cast : ZMod x → ZMod (Nat.lcm d₀ d))).card ≤
      crtPairCap (d₀ / Nat.gcd d₀ d) (d / Nat.gcd d₀ d) j₀ j := by
  let L := Nat.lcm d₀ d
  have hL : 0 < L := Nat.lcm_pos hd₀ hd
  have hLx : L ∣ x := Nat.lcm_dvd h₀x hdx
  have cast_comp {e : ℕ} (he : e ∣ L) (z : ZMod x) :
      (ZMod.cast (ZMod.cast z : ZMod L) : ZMod e) = ZMod.cast z :=
    DFunLike.congr_fun (ZMod.castHom_comp he hLx) z
  have h := card_le_crtPairCap_of_projections hL hd₀ hd (Nat.dvd_lcm_left ..)
    (Nat.dvd_lcm_right ..) ((rowResidues S x Y).image (ZMod.cast : ZMod x → ZMod L))
    _ _ (fun z hz => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
      rw [cast_comp (Nat.dvd_lcm_left ..), cast_comp (Nat.dvd_lcm_right ..)]
      exact ⟨Finset.mem_image_of_mem _ (rowResidues_mono S x hY₀ hu),
        Finset.mem_image_of_mem _ (rowResidues_mono S x hY₁ hu)⟩) hj₀ hj
  simpa only [L, Nat.div_self hL, Nat.one_mul] using h

end Erdos361
