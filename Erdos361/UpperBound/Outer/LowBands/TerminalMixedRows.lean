module

public import Erdos361.UpperBound.Outer.Bands.CoupledRows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Physical mixed words with a terminal row -/

@[expose] public section

namespace Erdos361

/-- A budgeted word with an earlier row and the terminal row has either a bounded missing
index or a weighted mass at most the spacing. The bounded index caps the terminal mass
at the actual strip width times its projected density. Sparsity halves the earlier row
at small indices. -/
def ScalarTerminalMixedRows (k m J D : ℕ) (a : ℝ) (mass : ℕ → ℝ) : Prop :=
  let M := ⌊bandJoin k / a⌋₊
  let w := bandJoin k - M * a
  ∀ i r u : ℕ, i < M - 1 → 0 < r → 0 < u →
    (r : ℝ) * (bandJoin k - i * a) + u * (bandJoin k - (M - 1 : ℕ) * a) < 1 + a →
    (∃ d j j' : ℕ, 0 < d ∧ d ≤ D ∧ ¬ d ∣ m ∧ 1 ≤ j ∧ j ≤ d ∧ 1 ≤ j' ∧ j' ≤ d ∧
      r * (j - 1) + u * (j' - 1) + 2 + (if r % 2 = 0 ∧ u % 2 = 0 ∧ d % 2 = 0 then 2 else 0) ≤ d ∧
      (d : ℝ) * mass i ≤ a * j ∧ (d : ℝ) * mass (M - 1) ≤ w * j' ∧
      (d < J → 2 * (d : ℝ) * mass i ≤ a * j)) ∨
    (r : ℝ) * mass i + u * mass (M - 1) ≤ a

/-- At a large index the density correction pays for one projected class in each row. -/
private theorem correctedBandRowMass_le_rank_sub_one {S : AddSubmonoid ℕ} {k n x E D i d j : ℕ}
    (hn : 0 < n) (hx : 0 < x) (hD : 0 < D) (hDd : D ≤ d) (hdx : d ∣ x) (hj : 1 ≤ j)
    (hproj : (projectedBandRow S x (E - i * x) d).card ≤ j) :
    correctedBandRowMass S k n x E D i ≤ ((x : ℝ) / n / d) * (j - 1 : ℕ) := by
  have hd := hD.trans_le hDd
  have hrec : (1 : ℝ) / d ≤ 1 / D :=
    one_div_le_one_div_of_le (by exact_mod_cast hD) (by exact_mod_cast hDd)
  have hround := mul_le_mul_of_nonneg_left hrec (show (0 : ℝ) ≤ (x : ℝ) / n by positivity)
  apply corrected_le_of (by positivity)
  calc
    _ ≤ ((x : ℝ) / n) * ((j : ℝ) / d) := bandRowMass_le_rank hn hx hd hdx hproj
    _ = ((x : ℝ) / n / d) * (j - 1 : ℕ) + ((x : ℝ) / n) * (1 / d) := by
      rw [Nat.cast_sub hj, Nat.cast_one]
      ring
    _ ≤ _ := add_le_add le_rfl (by simpa only [mul_one_div] using hround)

/-- A strict numerical budget supplies the physical terminal mixed-word alternatives. -/
theorem scalarTerminalMixedRows_of_physical {S : AddSubmonoid ℕ} {k n x E E₀ D m J : ℕ}
    (hn : 0 < n) (hx : 0 < x) (hxS : x ∈ S) (hmin : ∀ y ∈ S, 0 < y → x ≤ y)
    (hmiss : n ∉ S) (hev : Even n) (hm : m ∣ n) (hD : 0 < D)
    (hE : E ≤ ⌊bandJoin k * n⌋₊) (hE₀ : E ≤ E₀) (hsparse : SparsePhases S n x E₀ J) :
    ScalarTerminalMixedRows k m J D ((x : ℝ) / n) (correctedBandRowMass S k n x E D) := by
  classical
  intro i r u hi hr hu hbud
  let a := (x : ℝ) / n
  let M := ⌊bandJoin k / a⌋₊
  change i < M - 1 at hi
  change (r : ℝ) * (bandJoin k - i * a) + u * (bandJoin k - (M - 1 : ℕ) * a) < 1 + a at hbud
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hY : ((E - i * x : ℕ) : ℝ) ≤ n * (bandJoin k - i * a) :=
    rowTop_le hn hx hE (show i < M by omega)
  have hZ : ((E - (M - 1) * x : ℕ) : ℝ) ≤ n * (bandJoin k - (M - 1 : ℕ) * a) :=
    rowTop_le hn hx hE (show M - 1 < M by omega)
  have hbudget : r * (E - i * x) + u * (E - (M - 1) * x) < n + x := by
    have h : (r : ℝ) * ((E - i * x : ℕ) : ℝ) + u * ((E - (M - 1) * x : ℕ) : ℝ) < n + x := by
      have hx' : (n : ℝ) * (1 + a) = n + x := by dsimp [a]; field_simp
      have h₁ := mul_le_mul_of_nonneg_left hY (Nat.cast_nonneg (α := ℝ) r)
      have h₂ := mul_le_mul_of_nonneg_left hZ (Nat.cast_nonneg (α := ℝ) u)
      have h₃ := mul_lt_mul_of_pos_left hbud hn'
      rw [hx'] at h₃
      nlinarith
    exact_mod_cast h
  obtain ⟨d, hdx, hdn, hd, hj, hj', hrank, hYcard, -, haper, hword⟩ :=
    exists_mixedRowRanks_aperiodic hmiss hxS hx hr hu hbudget
  simp only [← projectedBandRow_eq_image] at hj hj' hrank hYcard haper hword
  let B := projectedBandRow S x (E - i * x) d
  let C := projectedBandRow S x (E - (M - 1) * x) d
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rcases le_or_gt d D with hdD | hdD
  · left
    have hCd : C.card ≤ d := projectedBandRow_card_le S x _ hd
    refine ⟨d, B.card, C.card, hd, hdD, fun h => hdn (h.trans hm), hj,
      projectedBandRow_card_le S x _ hd, hj', hCd, ?_, ?_, ?_, ?_⟩
    · split_ifs with hp
      · let : NeZero d := ⟨hd.ne'⟩
        exact mixedRowRanks_even hev hp.2.2 hp.1 hp.2.1 (by omega) hj hj' haper hword
      · exact (add_zero _).trans_le hrank
    · exact mul_corrected_le hn hd' (by exact_mod_cast hYcard)
    · exact correctedBandRowMass_last_mul_le_projection hn hx hxS hmin hd hdx hE
        (hCd.trans hdD) le_rfl
    · intro hdJ
      have hhalf := two_mul_row_card_mul_le_projectedBandRow hx hd hdx hdn hdJ hsparse
        ((Nat.sub_le E (i * x)).trans hE₀)
      apply mul_corrected_le hn (by positivity)
      rw [← mul_assoc, mul_comm _ (2 : ℝ)]
      exact_mod_cast hhalf
  · right
    have hX := correctedBandRowMass_le_rank_sub_one (k := k) hn hx hD hdD.le hdx hj
      (show (projectedBandRow S x (E - i * x) d).card ≤ B.card from le_rfl)
    have hY := correctedBandRowMass_le_rank_sub_one (k := k) hn hx hD hdD.le hdx hj'
      (show (projectedBandRow S x (E - (M - 1) * x) d).card ≤ C.card from le_rfl)
    have hrank' : r * (B.card - 1) + u * (C.card - 1) ≤ d := (Nat.le_add_right _ 2).trans hrank
    have hsum : (r : ℝ) * (B.card - 1 : ℕ) + u * (C.card - 1 : ℕ) ≤ d := by
      exact_mod_cast hrank'
    calc
      _ ≤ r * (a / d * (B.card - 1 : ℕ)) + u * (a / d * (C.card - 1 : ℕ)) :=
        add_le_add (mul_le_mul_of_nonneg_left hX (by positivity))
          (mul_le_mul_of_nonneg_left hY (by positivity))
      _ = a / d * ((r : ℝ) * (B.card - 1 : ℕ) + u * (C.card - 1 : ℕ)) := by ring
      _ ≤ a / d * d := mul_le_mul_of_nonneg_left hsum (by dsimp [a]; positivity)
      _ = a := div_mul_cancel₀ _ hd'.ne'

/-- The weighted rank bounds give the numerical alternatives at upper
bounds on the spacing and terminal width, even if the actual width is zero. -/
theorem ScalarTerminalMixedRows.word_le_frozen {k m J D i r u : ℕ}
    {a spacing width large small : ℝ} {mass : ℕ → ℝ}
    (hmodel : ScalarTerminalMixedRows k m J D a mass) (ha : 0 < a) (has : a ≤ spacing)
    (hw : 0 < width) (haw : bandJoin k - ⌊bandJoin k / a⌋₊ * a ≤ width)
    (hi : i < ⌊bandJoin k / a⌋₊ - 1)
    (hr : 0 < r) (hu : 0 < u)
    (hbud : (r : ℝ) * (bandJoin k - i * a) + u * (bandJoin k - (⌊bandJoin k / a⌋₊ - 1 : ℕ) * a)
      < 1 + a)
    (hcaps : ∀ d j j' : ℕ, 0 < d → d ≤ D → ¬ d ∣ m → 1 ≤ j → 1 ≤ j' →
      r * (j - 1) + u * (j' - 1) + 2 + (if r % 2 = 0 ∧ u % 2 = 0 ∧ d % 2 = 0 then 2 else 0) ≤ d →
      (d < J → ((r : ℝ) * j + u * j') / d ≤ small) ∧ (J ≤ d → ((r : ℝ) * j + u * j') / d ≤ large)) :
    let M := ⌊bandJoin k / a⌋₊
    (r : ℝ) * (mass i / spacing) + u * (mass (M - 1) / width) ≤ large ∨
      2 * (r : ℝ) * (mass i / spacing) + u * (mass (M - 1) / width) ≤ small ∨
      (r : ℝ) * mass i + u * mass (M - 1) ≤ spacing := by
  intro M
  rcases hmodel i r u hi hr hu hbud with
    ⟨d, j, j', hd, hdD, hdm, hj, -, hj', -, hrank, hX, hY, hhalf⟩ | htail
  swap
  · exact Or.inr (Or.inr (htail.trans has))
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hspacing : 0 < spacing := ha.trans_le has
  have hterm : mass (M - 1) / width ≤ (j' : ℝ) / d := by
    rw [div_le_div_iff₀ hw hd', mul_comm _ (d : ℝ), mul_comm (j' : ℝ)]
    exact hY.trans (mul_le_mul_of_nonneg_right haw (by positivity))
  have hweight {p : ℝ} (hp : p ≤ (j : ℝ) / d) :
      (r : ℝ) * p + u * (mass (M - 1) / width) ≤ ((r : ℝ) * j + u * j') / d := by
    rw [add_div, mul_div_assoc, mul_div_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left hp (by positivity))
      (mul_le_mul_of_nonneg_left hterm (by positivity))
  obtain ⟨hsmall, hlarge⟩ := hcaps d j j' hd hdD hdm hj hj' hrank
  rcases lt_or_ge d J with hdJ | hdJ
  · have h : 2 * mass i / spacing ≤ (j : ℝ) / d := by
      rw [div_le_div_iff₀ hspacing hd', mul_comm (j : ℝ)]
      calc
        _ = 2 * (d : ℝ) * mass i := by ring
        _ ≤ a * j := hhalf hdJ
        _ ≤ spacing * j := mul_le_mul_of_nonneg_right has (by positivity)
    right
    left
    calc
      _ = (r : ℝ) * (2 * mass i / spacing) + u * (mass (M - 1) / width) := by ring
      _ ≤ _ := (hweight h).trans (hsmall hdJ)
  · have h : mass i / spacing ≤ (j : ℝ) / d := by
      rw [div_le_div_iff₀ hspacing hd', mul_comm _ (d : ℝ), mul_comm (j : ℝ)]
      exact hX.trans (mul_le_mul_of_nonneg_right has (by positivity))
    exact Or.inl ((hweight h).trans (hlarge hdJ))

/-- The numerical alternatives at the actual spacing and a positive
terminal width. At a small index only the earlier row gets the factor two. -/
theorem ScalarTerminalMixedRows.word_le {k m J D i r u : ℕ} {a large small : ℝ} {mass : ℕ → ℝ}
    (hmodel : ScalarTerminalMixedRows k m J D a mass) (ha : 0 < a)
    (hw : 0 < bandJoin k - ⌊bandJoin k / a⌋₊ * a) (hi : i < ⌊bandJoin k / a⌋₊ - 1)
    (hr : 0 < r) (hu : 0 < u)
    (hbud : (r : ℝ) * (bandJoin k - i * a) + u * (bandJoin k - (⌊bandJoin k / a⌋₊ - 1 : ℕ) * a)
      < 1 + a)
    (hcaps : ∀ d j j' : ℕ, 0 < d → d ≤ D → ¬ d ∣ m → 1 ≤ j → 1 ≤ j' →
      r * (j - 1) + u * (j' - 1) + 2 + (if r % 2 = 0 ∧ u % 2 = 0 ∧ d % 2 = 0 then 2 else 0) ≤ d →
      (d < J → ((r : ℝ) * j + u * j') / d ≤ small) ∧ (J ≤ d → ((r : ℝ) * j + u * j') / d ≤ large)) :
    let M := ⌊bandJoin k / a⌋₊
    let w := bandJoin k - M * a
    (r : ℝ) * (mass i / a) + u * (mass (M - 1) / w) ≤ large ∨
      2 * (r : ℝ) * (mass i / a) + u * (mass (M - 1) / w) ≤ small ∨
      (r : ℝ) * mass i + u * mass (M - 1) ≤ a :=
  hmodel.word_le_frozen ha le_rfl hw le_rfl hi hr hu hbud hcaps

end Erdos361
