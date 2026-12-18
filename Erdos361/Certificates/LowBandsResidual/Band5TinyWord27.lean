module

public import Erdos361.Certificates.LowBandsResidual.Band5TinySampling27
public import Erdos361.Certificates.LowBandsResidual.WordThreshold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Erdos361.Certificates.LowBandsResidual.Through27Tiny

open BandsScalar BandsCoupled

noncomputable abbrev density (f : Bool) :=
  scalarDensity residualSmall5Through27 residualLarge5Through27 (real (band5TopCap f))

theorem antitone_density (f : Bool) : Antitone (density f) := by
  obtain ⟨hp,hl,-⟩ := profileOK_sound profile5Through27_ok
  intro h k hk
  exact min_le_min (max_le_max (div_le_div_of_nonneg_right (hp hk) (by norm_num)) (hl hk)) le_rfl

def wordOK (f : Bool) (v : Word) (R₁ R₂ : ℕ) : Bool :=
  allFrom (mixedOrderOK 420 28 (.scalar (band5TopCap f) (band5StripCap f)) v R₁ R₂)
      (mixedBound - 2) 2 && mixedTailOK v R₁ R₂

theorem interval_bounds {f : Bool} {a t upper w : ℝ} {l h : ℕ} {F : ℝ → ℝ}
    (ha : 0 < a) (hhi : upper ≤ T) (hlo : 0 < upper-w)
    (ht : upper-w < t ∧ t ≤ upper)
    (hl : (l:ℝ)*upper ≤ 1) (hh : 1 ≤ ((h:ℝ)+1)*(upper-w))
    (hF : ∀ e, 0 < e → e ≤ 1/672 → ∀ z ∈ Set.Ioc (0:ℝ) T, density f (scalarArity e z) ≤ F z) :
    density f (scalarArity a t) ≤ density f l ∧ density f h ≤ F t := by
  have ht0 : 0 < t := hlo.trans ht.1
  have hlow : l ≤ scalarArity a t :=
    (Nat.le_floor ((le_div_iff₀ ht0).mpr ((mul_le_mul_of_nonneg_left ht.2 (Nat.cast_nonneg l)).trans hl))).trans
      (floor_recip_le_scalarArity ha ht0)
  have hp : 1 < ((h:ℝ)+1)*t :=
    lt_of_le_of_lt hh (mul_lt_mul_of_pos_left ht.1 (by positivity))
  let e := min (1/672:ℝ) (((h:ℝ)+1)*t-1)
  have he : 0 < e := lt_min (by norm_num) (by linarith)
  have he' : e ≤ ((h:ℝ)+1)*t-1 := min_le_right _ _
  have hceil : ⌈(1+e)/t⌉₊ ≤ h+1 := by
    apply Nat.ceil_le.mpr
    rw [div_le_iff₀ ht0, Nat.cast_add, Nat.cast_one]
    linarith
  have hx : scalarArity e t ≤ h := by unfold scalarArity; omega
  exact ⟨antitone_density f hlow, (antitone_density f hx).trans
    (hF _ he (min_le_left _ _) _ ⟨ht0,ht.2.trans hhi⟩)⟩

noncomputable def deficit (a : ℝ) (F : ℝ → ℝ) (mass : ℕ → ℝ) (i : ℕ) :=
  max 0 (a*F (height a i) - mass i)

theorem word_gain {f : Bool} {a : ℝ} {mass : ℕ → ℝ} {F : ℝ → ℝ}
    (ha : 0 < a) (hsmall : a ≤ 1/672) (hnn : ∀ i, 0 ≤ mass i)
    (hm : ScalarRowModel 5 a residualSmall5Through27 residualLarge5Through27 (real (band5TopCap f))
      (real (band5StripCap f)) mass) (hmix : ScalarMixedRows 5 420 28 a mass)
    (hF : ∀ e, 0 < e → e ≤ 1/672 → ∀ z ∈ Set.Ioc (0:ℝ) T, density f (scalarArity e z) ≤ F z)
    {hi lo w x y : ℝ} {h₁ h₂ l₁ l₂ R₁ R₂ : ℕ} {v : Word}
    (hok : wordOK f v R₁ R₂ = true) (hr : 0 < v.r) (hu : 0 < v.u)
    (hxl : density f l₁ = x) (hxh : density f h₁ = x)
    (hyl : density f l₂ = y) (hyh : density f h₂ = y)
    (hRg : x ≤ (R₁:ℝ)/grid) (hSg : y ≤ (R₂:ℝ)/grid)
    (hpos : 0 ≤ w) (hhi : hi ≤ T) (hsep : lo ≤ hi - w) (hlow : 2/672 ≤ lo-w)
    (h₁a : (l₁:ℝ)*hi ≤ 1) (h₁b : 1 ≤ ((h₁:ℝ)+1)*(hi-w))
    (h₂a : (l₂:ℝ)*lo ≤ 1) (h₂b : 1 ≤ ((h₂:ℝ)+1)*(lo-w))
    (hbudget : (v.r:ℝ)*hi + v.u*lo ≤ 1) (hgain : 0 ≤ x+y-(v.bound:ℝ)/grid) :
    (w-a)*(x+y-(v.bound:ℝ)/grid) ≤
      chunk (deficit a F mass) a hi w + chunk (deficit a F mass) a lo w := by
  obtain ⟨hord, htail⟩ := Bool.and_eq_true_iff.mp hok
  apply paired_chunks ha hgain
  intro k hk
  let i := first a hi + k
  let j := first a lo + k
  have hlo : lo ≤ T := by linarith
  have hiwin := sample_height ha hhi hpos hk
  have hjwin := sample_height ha hlo hpos hk
  have hij : i < j := by
    have h := sample_order ha hhi hpos hsep
    dsimp [i,j]
    omega
  have hjM : j+1 < ⌊T/a⌋₊ := by
    have h := sample_end ha hsmall hlo hpos hlow
    dsimp [j]
    omega
  obtain ⟨hx, hx'⟩ := interval_bounds ha hhi (by linarith) hiwin h₁a h₁b hF
  obtain ⟨hy, hy'⟩ := interval_bounds ha hlo (by linarith) hjwin h₂a h₂b hF
  rw [hxl] at hx
  rw [hxh] at hx'
  rw [hyl] at hy
  rw [hyh] at hy'
  have hrow (m : ℕ) (hmM : m < ⌊T/a⌋₊) : mass m ≤ a*density f (scalarArity a (height a m)) :=
    scalarRowModel_le_density ha (profileOK_sound profile5Through27_ok).2.2 hm hmM
  have hcap (m : ℕ) (hmM : m < ⌊T/a⌋₊) : mass m ≤ a*real (band5TopCap f) :=
    (hrow m hmM).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) ha.le)
  have hX : mass i ≤ a*(R₁:ℝ)/grid := by
    rw [mul_div_assoc]
    exact (hrow i (by omega)).trans (mul_le_mul_of_nonneg_left (hx.trans hRg) ha.le)
  have hY : mass j ≤ a*(R₂:ℝ)/grid := by
    rw [mul_div_assoc]
    exact (hrow j (by omega)).trans (mul_le_mul_of_nonneg_left (hy.trans hSg) ha.le)
  have hbud : (v.r:ℝ)*height a i + v.u*height a j < 1+a :=
    ((add_le_add (mul_le_mul_of_nonneg_left hiwin.2 (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left hjwin.2 (Nat.cast_nonneg _))).trans hbudget).trans_lt (by linarith)
  obtain ⟨d,n,n',hd,hdm,hn,hnd,hn',hn'd,hrank,hx₀,hy₀,hhalf⟩ :=
    hmix i j v.r v.u hij hjM hr hu hbud
  have hprice : mass i + mass j ≤ a*(v.bound:ℝ)/grid := by
    rcases lt_or_ge d mixedBound with hlt | hge
    · exact word_enum_of_threshold (tp := .scalar (band5TopCap f) (band5StripCap f))
        ha hX hY (hnn i) (hnn j) hr hu hn hn' hrank hx₀ hy₀ hd hdm hnd hn'd hhalf
        (fun _ _ _ => hcap i (by omega)) (fun _ _ _ => hcap j (by omega)) hlt hord
    · exact word_tail ha hX hY (hnn i) (hnn j) hr hu hn hn' hrank hx₀ hy₀ hge htail
  change a*(x+y-(v.bound:ℝ)/grid) ≤ deficit a F mass i + deficit a F mass j
  rw [mul_div_assoc] at hprice
  have hxF : x ≤ F (height a i) := hx'
  have hyF : y ≤ F (height a j) := hy'
  unfold deficit
  nlinarith only [hprice, mul_le_mul_of_nonneg_left hxF ha.le, mul_le_mul_of_nonneg_left hyF ha.le,
    le_max_right (0:ℝ) (a*F (height a i)-mass i), le_max_right (0:ℝ) (a*F (height a j)-mass j)]

end Erdos361.Certificates.LowBandsResidual.Through27Tiny
