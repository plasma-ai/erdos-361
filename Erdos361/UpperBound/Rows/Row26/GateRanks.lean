module

public import Erdos361.UpperBound.Anchors.A15.DoubledLarge
public import Erdos361.UpperBound.Anchors.A15.DoubledRankCost
public import Erdos361.UpperBound.Rows.Row26.Basic
import Erdos361.UpperBound.Rows.T6.ProfileMass
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.GetD
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Row 26: rank words in the moving doubled gate

The moving doubled gate of row 26 works on multiples of `4620` with least-element ratio
`a ≥ A = 133/5720`. A violating doubled pair gives a contracted quotient whose tail labels
start at height `1/2 - a`, so every target word costs at least `ℓ = 1/2 + A = 2993/5720`. This
file states the width cap of a quotient through a fixed cutoff `c` against a benchmark `v`
(`MixedRankWidthCap`), as anchor A15 does at `921/3080`
(`Anchors/A15/DoubledLargePhysical.lean`), and proves that it bounds the prefix
(`tailCap_of_mixedRankWidthCap`).
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row26

open Shared T6 A15

/-- A word of occupied ranks that passes the contracted tests pays the given cost floor. -/
def RankCostsAt (modulus : ℕ) (cost : ℝ) (e m : ℕ) (first : ℕ → ℝ) : Prop :=
  ∀ {k : ℕ} (ranks : Fin k → ℕ), (∀ i, ranks i ∈ Finset.Icc 1 m) →
    (∀ d : ℕ, 1 < d → d ∣ e → ¬ d ∣ modulus → contractedRank e d ≤ ∑ i, ranks i * d / e) →
    cost ≤ ∑ i, first (ranks i)

/-- The mixed-rank cost at the minimum of row 26. -/
abbrev MixedRankCosts := RankCostsAt 4620 (2993 / 5720)

/-- A bound on the sum of widths from the minimum scale and arbitrary mixed-rank words. -/
def RankWidthCapAt (modulus : ℕ) (minimum c v : ℝ) (e : ℕ) : Prop :=
  Odd e → ∀ (m : ℕ) (first : ℕ → ℝ), m ≤ (e - 1) / 2 →
    (∀ j ∈ Finset.Icc 1 m, minimum ≤ first j) → (∀ j ∈ Finset.Icc 1 m, first j ≤ c) →
    RankCostsAt modulus (1 / 2 + minimum) e m first →
    (c - minimum) + ∑ j ∈ Finset.Icc 1 m, (c - first j) ≤ (e : ℝ) * v

/-- A mixed-rank width bound at the modulus and minimum of row 26. -/
abbrev MixedRankWidthCap (c v : ℝ) (e : ℕ) : Prop :=
  Odd e → ∀ (m : ℕ) (first : ℕ → ℝ), m ≤ (e - 1) / 2 →
    (∀ j ∈ Finset.Icc 1 m, (133 / 5720 : ℝ) ≤ first j) → (∀ j ∈ Finset.Icc 1 m, first j ≤ c) →
    MixedRankCosts e m first →
    (c - 133 / 5720) + ∑ j ∈ Finset.Icc 1 m, (c - first j) ≤ (e : ℝ) * v

/-- The prefix cap through `c` at a contracted doubled quotient of order `d` on multiples of
`4620`, with tails from height `1/2 - a`. -/
def TailCap (c v : ℝ) (d : ℕ) : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
    StandingProfile U S P a → (∀ᶠ n : ℕ in U, 4620 ∣ n) → 133 / 5720 ≤ a →
    ∀ (L : Finset (ZMod d)) (b : ZMod d), 0 ∈ L → 2 * L.card + 1 = d → b ∉ L + L →
      ContractedTailRanks L b → (∀ᶠ n : ℕ in U, (n : ZMod d) = b) →
      (∀ r ∈ L, ProfileTail U S (1 : ZMod d) r (1 / 2 - a)) → P c ≤ v

/-- The moving prefix cap at a contracted doubled quotient of order `d` on the stated modulus:
the profile at every cutoff `s ∈ [133/440, 7/23]` is at most row 26's bound. -/
def MovingTailCapOn (modulus d : ℕ) : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a s : ℝ),
    StandingProfile U S P a → (∀ᶠ n : ℕ in U, modulus ∣ n) → 133 / 5720 ≤ a →
    133 / 440 ≤ s → s ≤ 7 / 23 →
    ∀ (L : Finset (ZMod d)) (b : ZMod d), 0 ∈ L → 2 * L.card + 1 = d → b ∉ L + L →
      ContractedTailRanks L b → (∀ᶠ n : ℕ in U, (n : ZMod d) = b) →
      (∀ r ∈ L, ProfileTail U S (1 : ZMod d) r (1 / 2 - a)) → P s ≤ bound s

/-- The moving prefix cap on multiples of `4620`. -/
abbrev MovingTailCap := MovingTailCapOn 4620

/-- A fixed-cutoff cap gives the moving cap where its cutoff covers `s` and its benchmark is at
most the bound; two caps split at a cutoff `c₀` cover the row. -/
theorem movingTailCap_of_tailCaps {c₀ c c' v v' : ℝ} {d : ℕ} (hcap : TailCap c v d)
    (hcap' : TailCap c' v' d)
    (hlow : ∀ s : ℝ, 133 / 440 ≤ s → s ≤ c₀ → s ≤ c ∧ v ≤ bound s)
    (hhigh : ∀ s : ℝ, c₀ ≤ s → s ≤ 7 / 23 → s ≤ c' ∧ v' ≤ bound s) : MovingTailCap d := by
  intro U S P a s hP hclass ha hs₁ hs₂ L b hL₀ hL hmiss hc hb htail
  have hmono := profile_monotone hP.toIsProfile
  rcases le_total s c₀ with hs | hs
  · obtain ⟨hsc, hvs⟩ := hlow s hs₁ hs
    exact (hmono hsc).trans ((hcap U S P a hP hclass ha L b hL₀ hL hmiss hc hb htail).trans hvs)
  · obtain ⟨hsc, hvs⟩ := hhigh s hs hs₂
    exact (hmono hsc).trans ((hcap' U S P a hP hclass ha L b hL₀ hL hmiss hc hb htail).trans hvs)

/-- A complementary pair of ranks is a valid mixed word. -/
theorem RankCostsAt.paired {modulus e m j k : ℕ} {cost : ℝ} {first : ℕ → ℝ}
    (hword : RankCostsAt modulus cost e m first)
    (hodd : Odd e) (hj : j ∈ Finset.Icc 1 m) (hk : k ∈ Finset.Icc 1 m)
    (hjk : j + k = (e + 1) / 2) : cost ≤ first j + first k := by
  have h := hword (![j, k]) (fun i => by fin_cases i <;> first | exact hj | exact hk)
    (fun d hd hdv _ => by
      simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using
        paired_contractedRank hodd (by omega : 0 < d) hdv hjk)
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using h

/-- A word using a single rank gives the repeated-rank floor. -/
theorem RankCostsAt.repeated {modulus e m j h : ℕ} {cost : ℝ} {first : ℕ → ℝ}
    (hword : RankCostsAt modulus cost e m first) (hj : j ∈ Finset.Icc 1 m) (hh : 0 < h)
    (hrank : ∀ d : ℕ, 1 < d → d ∣ e → ¬ d ∣ modulus → contractedRank e d ≤ h * (j * d / e)) :
    cost / h ≤ first j := by
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have h := hword (fun _ : Fin h => j) (fun _ => hj) (fun d hd hdv hb => by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
      using hrank d hd hdv hb)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact (div_le_iff₀ hh').mpr (by simpa only [mul_comm] using h)

/-- The complementary pair floor with the constants of row 26. -/
theorem MixedRankCosts.paired {e m j k : ℕ} {first : ℕ → ℝ} (hword : MixedRankCosts e m first)
    (hodd : Odd e) (hj : j ∈ Finset.Icc 1 m) (hk : k ∈ Finset.Icc 1 m)
    (hjk : j + k = (e + 1) / 2) : (2993 / 5720 : ℝ) ≤ first j + first k :=
  RankCostsAt.paired hword hodd hj hk hjk

/-- The repeated-rank floor with the constants of row 26. -/
theorem MixedRankCosts.repeated {e m j h : ℕ} {first : ℕ → ℝ}
    (hword : MixedRankCosts e m first) (hj : j ∈ Finset.Icc 1 m) (hh : 0 < h)
    (hrank : ∀ d : ℕ, 1 < d → d ∣ e → ¬ d ∣ 4620 → contractedRank e d ≤ h * (j * d / e)) :
    (2993 / 5720 : ℝ) / h ≤ first j :=
  RankCostsAt.repeated hword hj hh hrank

private theorem ranked_labels (E : Finset ℕ) (height : ℕ → ℝ) :
    ∃ label : ℕ → ℕ, (∀ j ∈ Finset.Icc 1 E.card, label j ∈ E) ∧
      Set.InjOn label (↑(Finset.Icc 1 E.card) : Set ℕ) ∧
      Set.SurjOn label (↑(Finset.Icc 1 E.card) : Set ℕ) (↑E : Set ℕ) ∧
      MonotoneOn (height ∘ label) (↑(Finset.Icc 1 E.card) : Set ℕ) := by
  classical
  let key (r : ℕ) : ℝ ×ₗ ℕ := toLex (height r, r)
  let R (r s : ℕ) := key r ≤ key s
  let : IsTrans ℕ R := ⟨fun _ _ _ => le_trans⟩
  let : Std.Antisymm R :=
    ⟨fun _ _ h h' => congrArg (fun x : ℝ ×ₗ ℕ => (ofLex x).2) (le_antisymm h h')⟩
  let : Std.Total R := ⟨fun r s => le_total (key r) (key s)⟩
  let : Std.Refl R := ⟨fun _ => le_rfl⟩
  let L := E.sort R
  let label (j : ℕ) := L.getD (j - 1) 0
  have hindex {j : ℕ} (hj : j ∈ Finset.Icc 1 E.card) : j - 1 < L.length := by
    have h := Finset.mem_Icc.mp hj
    have hlen : L.length = E.card := E.length_sort R
    omega
  have hget {j : ℕ} (hj : j ∈ Finset.Icc 1 E.card) : label j = L.get ⟨j - 1, hindex hj⟩ :=
    List.getD_eq_get L 0 ⟨j - 1, hindex hj⟩
  refine ⟨label, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rw [hget hj]
    exact (Finset.mem_sort R).mp (List.get_mem L _)
  · intro i hi j hj hij
    have hi' := Finset.mem_Icc.mp hi
    have hj' := Finset.mem_Icc.mp hj
    rw [hget hi, hget hj] at hij
    have hd := congrArg Fin.val ((E.sort_nodup R).injective_get hij)
    change i - 1 = j - 1 at hd
    omega
  · intro r hr
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp ((Finset.mem_sort R).mpr hr)
    have hi' : (i : ℕ) < E.card := by simpa only [Finset.length_sort] using i.isLt
    have hij : (i : ℕ) + 1 ∈ Finset.Icc 1 E.card :=
      Finset.mem_Icc.mpr ⟨by omega, Nat.succ_le_of_lt hi'⟩
    refine ⟨i + 1, hij, ?_⟩
    rw [hget hij]
    simpa only [Nat.add_sub_cancel] using hi
  · intro i hi j hj hij
    change height (label i) ≤ height (label j)
    rw [hget hi, hget hj]
    have h := (E.pairwise_sort R).rel_get_of_le
      (show (⟨i - 1, hindex hi⟩ : Fin L.length) ≤ ⟨j - 1, hindex hj⟩ from
        Nat.sub_le_sub_right hij 1)
    exact Prod.Lex.monotone_fst_ofLex (show key _ ≤ key _ from h)

private theorem support_card_of_doubled_tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a c H : ℝ} {e : ℕ} [NeZero e] {E : Finset ℕ}
    (D : DenseMassData U S P a c e 1 E) (hP : StandingProfile U S P a)
    (hE : E ⊆ Finset.Ioo 0 e) (hH : 0 ≤ H) (hc₀ : 0 ≤ c) (hc : c < 1 - H)
    (T : Finset (ZMod e)) (b : ZMod e) (hT : 2 * T.card + 1 = e)
    (htail : ∀ r ∈ T, ProfileTail U S (1 : ZMod e) r H)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) : E.card ≤ (e - 1) / 2 := by
  classical
  let A := (insert 0 E).image (Nat.cast : ℕ → ZMod e)
  let B := T.image (fun r => b - r)
  have hA₀ : 0 ∉ E := by
    intro h
    exact (Nat.lt_irrefl 0) (Finset.mem_Ioo.mp (hE h)).1
  have hA : A.card = E.card + 1 := by
    have hlt (r : ℕ) (hr : r ∈ insert 0 E) : r < e := by
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact NeZero.pos e
      · exact (Finset.mem_Ioo.mp (hE hr)).2
    change ((insert 0 E).image (Nat.cast : ℕ → ZMod e)).card = E.card + 1
    rw [Finset.card_image_of_injOn ?_, Finset.card_insert_of_notMem hA₀]
    intro r hr r' hr' h
    have hv := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt (hlt r hr), ZMod.val_natCast_of_lt (hlt r' hr')] at hv
  have hB : B.card = T.card := Finset.card_image_of_injective _ sub_right_injective
  have hunit : IsUnit ((1 : ℕ) : ZMod e) := by simp
  have hb' : ∀ᶠ n : ℕ in U, ((1 : ℕ) : ZMod e) * (n : ZMod e) = b := by simpa using hb
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    obtain ⟨r, hr, hrx⟩ := Finset.mem_image.mp hxA
    obtain ⟨t, ht, htx⟩ := Finset.mem_image.mp hxB
    have hres : (∑ i : Fin 1, ((fun _ : Fin 1 => r) i : ZMod e)) + t = b := by
      simp only [Fin.sum_univ_one, hrx, ← htx, sub_add_cancel]
    have h := first_word_ge_of_tail_with_zero D hP hunit hH
      (by simpa only [Nat.cast_one] using htail t ht) hb' (fun _ : Fin 1 => r) (fun _ => hr) hres
    simp only [Fin.sum_univ_one] at h
    have hupper : (if r = 0 then 0 else D.height r) ≤ c := by
      split_ifs with hr₀
      · exact hc₀
      · exact (D.height_mem r ((Finset.mem_insert.mp hr).resolve_left hr₀)).2
    linarith only [h, hupper, hc]
  have hU := Finset.card_le_univ (A ∪ B)
  rw [Finset.card_union_of_disjoint hdisj, hA, hB, ZMod.card] at hU
  omega

/-- A mixed-rank width cap bounds the profile of a contracted doubled quotient. -/
theorem profile_le_of_rankWidths {modulus e : ℕ} {minimum a c v : ℝ}
    {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    (hP : StandingProfile U S P a) (hclass : ∀ᶠ n in U, modulus ∣ n)
    (ha : minimum ≤ a) (ha₀ : 0 < minimum) (hc₀ : 0 ≤ c) (hc : c ≤ 1 / 2)
    (hv : 0 ≤ v) (hwidth : RankWidthCapAt modulus minimum c v e)
    (T : Finset (ZMod e)) (b : ZMod e) (hT₀ : 0 ∈ T) (hT : 2 * T.card + 1 = e)
    (hc' : ContractedTailRanks T b) (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (htail : ∀ r ∈ T, ProfileTail U S (1 : ZMod e) r (1 / 2 - a)) : P c ≤ v := by
  classical
  by_cases ha' : a ≤ c
  swap
  · rw [profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ (le_of_not_ge ha')]
    exact hv
  have he₀ : 0 < e := by omega
  have : NeZero e := ⟨he₀.ne'⟩
  have hodd : Odd e := ⟨T.card, by omega⟩
  have hunit : IsUnit ((1 : ℕ) : ZMod e) := by simp
  obtain ⟨E, hE, ⟨D⟩⟩ := exists_massData hP hc₀ he₀ hunit
  have hH : (0 : ℝ) ≤ 1 / 2 - a := by linarith only [ha', hc]
  have hbudget : (1 / 2 + minimum) ≤ 1 - (1 / 2 - a) := by linarith only [ha]
  have hm := support_card_of_doubled_tail D hP hE hH hc₀ (by linarith only [hc, ha, ha₀]) T b hT
    htail hb
  have hb' : ∀ᶠ n : ℕ in U, ((1 : ℕ) : ZMod e) * (n : ZMod e) = b := by simpa using hb
  have htail' (r : ZMod e) (hr : r ∈ T) : ProfileTail U S ((1 : ℕ) : ZMod e) r (1 / 2 - a) := by
    simpa only [Nat.cast_one] using htail r hr
  have hadm {d : ℕ} (hd : d ∣ e) (hb₀ : (b.cast : ZMod d) ≠ 0) : ¬ d ∣ modulus := by
    intro hdmodulus
    obtain ⟨n, hn, hbₙ⟩ := (hclass.and hb).exists
    apply hb₀
    rw [← hbₙ, ZMod.cast_natCast hd n]
    exact (ZMod.natCast_eq_zero_iff n d).mpr (hdmodulus.trans hn)
  obtain ⟨label, hlabel, hinj, hsurj, hmono⟩ := ranked_labels E D.height
  let first (j : ℕ) := D.height (label j)
  let A (j : ℕ) := insert 0 ((Finset.Icc 1 j).image label)
  have hzero : 0 ∉ E := by
    intro hz
    exact (Nat.lt_irrefl 0) (Finset.mem_Ioo.mp (hE hz)).1
  have hA₀ (j : ℕ) : 0 ∈ A j := Finset.mem_insert_self _ _
  have hbound {j : ℕ} (hj : j ∈ Finset.Icc 1 E.card) : j ≤ E.card := (Finset.mem_Icc.mp hj).2
  have hAsub {j : ℕ} (hj : j ∈ Finset.Icc 1 E.card) : (Finset.Icc 1 j).image label ⊆ E := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
    have hib := Finset.mem_Icc.mp hi
    exact hlabel i (Finset.mem_Icc.mpr ⟨hib.1, hib.2.trans (hbound hj)⟩)
  have hA {j : ℕ} (hj : j ∈ Finset.Icc 1 E.card) : j + 1 ≤ (A j).card := by
    have hjinj : Set.InjOn label (↑(Finset.Icc 1 j) : Set ℕ) := by
      apply hinj.mono
      intro i hi
      have hh := Finset.mem_Icc.mp hi
      exact Finset.mem_Icc.mpr ⟨hh.1, hh.2.trans (hbound hj)⟩
    simp only [A, Finset.card_insert_of_notMem (fun h => hzero (hAsub hj h)),
      Finset.card_image_of_injOn hjinj, Nat.card_Icc, Nat.add_sub_cancel, le_refl]
  have hAE {j : ℕ} (hj : j ∈ Finset.Icc 1 E.card) : A j ⊆ insert 0 E :=
    Finset.insert_subset_insert _ (hAsub hj)
  have hcost {j r : ℕ} (hj : j ∈ Finset.Icc 1 E.card) (hr : r ∈ A j) :
      (if r = 0 then 0 else D.height r) ≤ first j := by
    split_ifs with hz
    · exact (D.height_mem (label j) (hlabel j hj)).1
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ((Finset.mem_insert.mp hr).resolve_left hz)
      have hib := Finset.mem_Icc.mp hi
      exact hmono (Finset.mem_Icc.mpr ⟨hib.1, hib.2.trans (hbound hj)⟩) hj hib.2
  have hmin (j : ℕ) (hj : j ∈ Finset.Icc 1 E.card) : minimum ≤ first j :=
    ha.trans (first_height_ge_minimum D hP (hlabel j hj))
  have hword : RankCostsAt modulus (1 / 2 + minimum) e E.card first := by
    intro k ranks hranks hrank
    exact hbudget.trans (contracted_rank_word_cost D hP hunit hH hE T b hT₀ hT hc' htail' hb'
      (fun i => A (ranks i)) ranks (fun i => first (ranks i)) (fun i => hA₀ (ranks i))
      (fun i => hA (hranks i)) (fun i => hAE (hranks i)) (fun i _ => hcost (hranks i))
      (fun d hd₁ hd hb₀ => hrank d hd₁ hd (hadm hd hb₀)))
  have hcap := hwidth hodd E.card first hm hmin
    (fun j hj => (D.height_mem (label j) (hlabel j hj)).2) hword
  have hsum : ∑ j ∈ Finset.Icc 1 E.card, (c - first j) = ∑ r ∈ E, (c - D.height r) :=
    Finset.sum_nbij label hlabel hinj hsurj (fun _ _ => rfl)
  rw [hsum] at hcap
  have hmZero := D.zero_mass
  rw [min_eq_left ha'] at hmZero
  have hmass : (e : ℝ) * P c ≤ (c - minimum) + ∑ r ∈ E, (c - D.height r) := by
    rw [D.total, Finset.sum_insert hzero]
    exact add_le_add (by linarith only [ha, hmZero]) (Finset.sum_le_sum D.packing)
  have hp := hmass.trans hcap
  exact le_of_mul_le_mul_left hp (by exact_mod_cast NeZero.pos e)

/-- A mixed-rank width cap bounds the prefix at the modulus and minimum of row 26. -/
theorem tailCap_of_mixedRankWidthCap {c v : ℝ} {e : ℕ} (hc₀ : 0 ≤ c) (hc : c ≤ 1 / 2)
    (hv : 0 ≤ v) (hwidth : MixedRankWidthCap c v e) : TailCap c v e := by
  intro U S P a hP hclass ha T b hT₀ hT _ hc' hb htail
  have hwidth' : RankWidthCapAt 4620 (133 / 5720) c v e := by
    unfold RankWidthCapAt
    rw [show (1 / 2 + 133 / 5720 : ℝ) = 2993 / 5720 by norm_num]
    exact hwidth
  exact profile_le_of_rankWidths hP hclass ha (by norm_num) hc₀ hc hv hwidth' T b hT₀ hT hc' hb htail

end Erdos361.Row26
