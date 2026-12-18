module

public import Erdos361.Certificates.Row0Planes.Rows
public import Erdos361.UpperBound.Rows.Row0.HallModel
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! # Finite rows of a planar model

A rational Freiman function on a prefix closed under sums up to its cutoff sorts the prefix
into lines. A positive member of a line above the zero line has its multiples on strictly
higher lines, so the number of lines at or above it bounds how far below the cutoff it can lie.
Each minimum class then holds few members of the line, and translating the top member of each
class by the multiples of the minimum gives the extent row. Pair sums of the cells of a
monotone path have strictly increasing heights, so they are disjoint in the doubled prefix.
-/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Row0

/-- Along a chain of multiples in the prefix, the heights are affine in the multiple. -/
theorem freiman_multiple {B : Finset ℕ} {w : ℕ → ℚ} (hw : FreimanFunctionOn B w) {y t : ℕ}
    (hchain : ∀ j ≤ t, j * y ∈ B) : w (t * y) = w 0 + t * (w y - w 0) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hzero : 0 ∈ B := by simpa using hchain 0 (Nat.zero_le _)
    have hy : y ∈ B := by simpa using hchain 1 (by omega)
    have hstep := hw (hchain (t + 1) le_rfl) hzero (hchain t (by omega)) hy
      (show (t + 1) * y + 0 = t * y + y by rw [Nat.add_mul, Nat.one_mul, Nat.add_zero])
    rw [ih fun j hj => hchain j (by omega)] at hstep
    push_cast
    linarith

/-- **Extent of a line.** In a prefix closed under sums up to `E`, a member `y` above the zero
line with `(v + 1) y ≤ E` has at least `v + 1` lines at or above its own. -/
theorem lines_above_of_le {B : Finset ℕ} {w : ℕ → ℚ} {E y v : ℕ} (hw : FreimanFunctionOn B w)
    (hzero : 0 ∈ B) (hclosed : ∀ s ∈ B, ∀ t ∈ B, s + t ≤ E → s + t ∈ B) (hy : y ∈ B)
    (hup : w 0 < w y) (hE : (v + 1) * y ≤ E) :
    v + 1 ≤ ((B.image w).filter (w y ≤ ·)).card := by
  classical
  have hchain (j : ℕ) (hj : j ≤ v + 1) : j * y ∈ B := by
    induction j with
    | zero => simpa using hzero
    | succ j ih =>
      have hle : (j + 1) * y ≤ E := (Nat.mul_le_mul_right y hj).trans hE
      rw [Nat.add_mul, Nat.one_mul]
      rw [Nat.add_mul, Nat.one_mul] at hle
      exact hclosed _ (ih (by omega)) _ hy hle
  have hheight (j : ℕ) (hj : j ≤ v + 1) : w (j * y) = w 0 + j * (w y - w 0) :=
    freiman_multiple hw fun i hi => hchain i (hi.trans hj)
  let φ : ℕ → ℚ := fun t => w ((t + 1) * y)
  have hφ : Set.InjOn φ (Finset.range (v + 1) : Set ℕ) := by
    intro s hs t ht hst
    have hs' : s + 1 ≤ v + 1 := by simpa using hs
    have ht' : t + 1 ≤ v + 1 := by simpa using ht
    change w ((s + 1) * y) = w ((t + 1) * y) at hst
    rw [hheight _ hs', hheight _ ht'] at hst
    have hpos : 0 < w y - w 0 := sub_pos.mpr hup
    have h₁ : ((s + 1 : ℕ) : ℚ) = (t + 1 : ℕ) := mul_right_cancel₀ hpos.ne' (add_left_cancel hst)
    have h₂ : s + 1 = t + 1 := by exact_mod_cast h₁
    omega
  calc
    v + 1 = ((Finset.range (v + 1)).image φ).card := by
      rw [Finset.card_image_of_injOn hφ, Finset.card_range]
    _ ≤ _ := by
      apply Finset.card_le_card
      intro r hr
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hr
      have ht' : t + 1 ≤ v + 1 := by simpa using ht
      refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (hchain _ ht'), ?_⟩
      change w y ≤ w ((t + 1) * y)
      rw [hheight _ ht']
      have hpos : 0 < w y - w 0 := sub_pos.mpr hup
      have ht1 : (1 : ℚ) ≤ ((t + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.succ_pos t
      nlinarith

/-- **Few members per minimum class.** If every member `y` of `A` has `E < (v + 1) y` and
`y ≤ E`, and `E < (K + 1) x`, each class modulo `x` holds at most `⌈(K + 1) v / (v + 1)⌉`
members of `A`. -/
theorem class_card_le {A : Finset ℕ} {x E v K : ℕ} (hx : 0 < x)
    (hA : ∀ y ∈ A, E < (v + 1) * y ∧ y ≤ E) (hE : E < (K + 1) * x) (c : ℕ) :
    (A.filter (· % x = c)).card ≤ ((K + 1) * v + v) / (v + 1) := by
  classical
  set Ac := A.filter (· % x = c) with hAc
  rcases Ac.eq_empty_or_nonempty with hempty | hne
  · rw [hempty, Finset.card_empty]
    exact Nat.zero_le _
  set lo := Ac.min' hne with hlo'
  set hi := Ac.max' hne with hhi'
  have hlo : lo ∈ Ac := Finset.min'_mem Ac hne
  have hhi : hi ∈ Ac := Finset.max'_mem Ac hne
  have hmem (y : ℕ) (hy : y ∈ Ac) : y ∈ A ∧ y % x = c := Finset.mem_filter.mp hy
  have hdiv (y : ℕ) : x * (y / x) + y % x = y := Nat.div_add_mod y x
  have hinj : Set.InjOn (· / x) (Ac : Set ℕ) := by
    intro y hy z hz hyz
    have h₁ := hdiv y
    have h₂ := hdiv z
    rw [(hmem y hy).2] at h₁
    rw [(hmem z hz).2] at h₂
    change y / x = z / x at hyz
    rw [← h₁, ← h₂, hyz]
  have hsub : Ac.image (· / x) ⊆ Finset.Icc (lo / x) (hi / x) := by
    intro t ht
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ht
    have hloy : lo ≤ y := Finset.min'_le Ac y hy
    have hyhi : y ≤ hi := Finset.le_max' Ac y hy
    exact Finset.mem_Icc.mpr ⟨Nat.div_le_div_right hloy, Nat.div_le_div_right hyhi⟩
  have hcard : Ac.card ≤ hi / x - lo / x + 1 := by
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc] at this
    omega
  have hlo₁ := (hA lo (hmem lo hlo).1).1
  have hhi₁ := (hA hi (hmem hi hhi).1).2
  have hlo₂ := hdiv lo
  have hhi₂ := hdiv hi
  rw [(hmem lo hlo).2] at hlo₂
  rw [(hmem hi hhi).2] at hhi₂
  have hle : lo / x ≤ hi / x := by
    have : lo ≤ hi := Finset.min'_le_max' Ac hne
    exact Nat.div_le_div_right this
  generalize lo / x = ql at hcard hlo₂ hle
  generalize hi / x = qh at hcard hhi₂ hle
  rw [Nat.le_div_iff_mul_le (Nat.succ_pos v)]
  zify [hle] at hcard hlo₁ hhi₁ hlo₂ hhi₂ hE ⊢
  have hx' : (0 : ℤ) < x := by exact_mod_cast hx
  have e₁ : (x : ℤ) * ((v + 1) * (qh - ql)) = (v + 1) * (hi - lo) := by
    linear_combination ((v : ℤ) + 1) * (hhi₂ - hlo₂)
  have e₂ : ((v : ℤ) + 1) * hi ≤ (v + 1) * E := mul_le_mul_of_nonneg_left hhi₁ (by positivity)
  have e₃ : (v : ℤ) * E ≤ v * ((K + 1) * x - 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h₁ : (x : ℤ) * ((v + 1) * (qh - ql)) < x * (v * (K + 1)) := by
    rw [e₁]
    nlinarith
  have h₂ := lt_of_mul_lt_mul_left h₁ hx'.le
  have e₄ : (Ac.card : ℤ) * (v + 1) ≤ (qh - ql + 1) * (v + 1) :=
    mul_le_mul_of_nonneg_right hcard (by positivity)
  nlinarith

/-- **Growth over a line.** If `Z` contains `0, x, …, K x`, translating the top member of
each class of `A` modulo `x` by `x, …, K x` gives `K` new sums per class. -/
theorem card_add_ge_classes {A Z : Finset ℕ} {x K : ℕ} (hx : 0 < x)
    (hZ : ∀ j ≤ K, j * x ∈ Z) :
    A.card + K * (A.image (· % x)).card ≤ (Z + A).card := by
  classical
  let C := A.image (· % x)
  let M : ℕ → ℕ := fun c => (A.filter (· % x = c)).sup id
  have hM (c : ℕ) (hc : c ∈ C) : M c ∈ A ∧ M c % x = c ∧ ∀ y ∈ A, y % x = c → y ≤ M c := by
    obtain ⟨y, hy, hyc⟩ := Finset.mem_image.mp hc
    have hne : (A.filter (· % x = c)).Nonempty := ⟨y, Finset.mem_filter.mpr ⟨hy, hyc⟩⟩
    obtain ⟨t, ht, hteq⟩ := Finset.exists_mem_eq_sup _ hne id
    have ht' := Finset.mem_filter.mp ht
    refine ⟨?_, ?_, fun z hz hzc => Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hz, hzc⟩)⟩
    · change (A.filter (· % x = c)).sup id ∈ A
      rw [hteq]
      exact ht'.1
    · change (A.filter (· % x = c)).sup id % x = c
      rw [hteq]
      exact ht'.2
  let N := (C ×ˢ Finset.Icc 1 K).image fun p => M p.1 + p.2 * x
  have hNinj : Set.InjOn (fun p : ℕ × ℕ => M p.1 + p.2 * x) ↑(C ×ˢ Finset.Icc 1 K) := by
    rintro ⟨c, j⟩ hcj ⟨c', j'⟩ hcj' heq
    simp only [Finset.mem_coe, Finset.mem_product] at hcj hcj'
    change M c + j * x = M c' + j' * x at heq
    have hcc : c = c' := by
      have := congrArg (· % x) heq
      simp only [Nat.add_mul_mod_self_right] at this
      rw [(hM c hcj.1).2.1, (hM c' hcj'.1).2.1] at this
      exact this
    subst hcc
    have : j * x = j' * x := by omega
    rw [Nat.mul_right_cancel hx this]
  have hdisj : Disjoint A N := by
    rw [Finset.disjoint_right]
    intro t ht htA
    obtain ⟨⟨c, j⟩, hcj, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hc, hj⟩ := Finset.mem_product.mp hcj
    dsimp only at htA
    obtain ⟨-, hMc, hmax⟩ := hM c hc
    have hres : (M c + j * x) % x = c := by rw [Nat.add_mul_mod_self_right, hMc]
    have hle := hmax _ htA hres
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hxj : x ≤ j * x := Nat.le_mul_of_pos_left x hj1
    omega
  have hsub : A ∪ N ⊆ Z + A := by
    intro t ht
    rcases Finset.mem_union.mp ht with htA | htN
    · exact Finset.mem_add.mpr ⟨0, by simpa using hZ 0 (Nat.zero_le _), t, htA, Nat.zero_add t⟩
    · obtain ⟨⟨c, j⟩, hcj, rfl⟩ := Finset.mem_image.mp htN
      obtain ⟨hc, hj⟩ := Finset.mem_product.mp hcj
      exact Finset.mem_add.mpr ⟨j * x, hZ j (Finset.mem_Icc.mp hj).2, M c, (hM c hc).1,
        Nat.add_comm _ _⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hNinj,
    Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel, Nat.mul_comm] at this
  exact this

/-- **The extent count.** With the class bound `H = ⌈(K + 1) v / (v + 1)⌉`, a line `A` whose
members lie above `E / (v + 1)` and a zero line containing `0, x, …, K x` satisfy
`K |A| ≤ H (|Z + A| - |A|)`. -/
theorem extent_card {A Z : Finset ℕ} {x E v K : ℕ} (hx : 0 < x)
    (hA : ∀ y ∈ A, E < (v + 1) * y ∧ y ≤ E) (hE : E < (K + 1) * x) (hZ : ∀ j ≤ K, j * x ∈ Z) :
    K * A.card ≤ ((K + 1) * v + v) / (v + 1) * ((Z + A).card - A.card) := by
  classical
  have hsplit : A.card = ∑ c ∈ A.image (· % x), (A.filter (· % x = c)).card :=
    Finset.card_eq_sum_card_image _ _
  have hclass : A.card ≤ (A.image (· % x)).card * (((K + 1) * v + v) / (v + 1)) := by
    rw [hsplit]
    calc
      _ ≤ ∑ _c ∈ A.image (· % x), ((K + 1) * v + v) / (v + 1) :=
        Finset.sum_le_sum fun c _ => class_card_le hx hA hE c
      _ = _ := by rw [Finset.sum_const, smul_eq_mul]
  have hgrow := card_add_ge_classes (A := A) hx hZ
  calc
    K * A.card ≤ K * ((A.image (· % x)).card * (((K + 1) * v + v) / (v + 1))) :=
      Nat.mul_le_mul_left K hclass
    _ = ((K + 1) * v + v) / (v + 1) * (K * (A.image (· % x)).card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

/-- The pair sums of `B` whose two heights add to at least `h`. -/
noncomputable def sumsAbove (B : Finset ℕ) (w : ℕ → ℚ) (h : ℚ) : Finset ℕ := by
  classical
  exact (B + B).filter fun s => ∃ y ∈ B, ∃ z ∈ B, y + z = s ∧ h ≤ w y + w z

/-- **Pair sums along a monotone path.** If line `F i` lies in `B` at height `H i`, with `H`
strictly increasing, the pair sums of the cells of a monotone path from `(i, j)` have total
size at most the number of pair sums of `B` with height at least `H i + H j`. -/
theorem path_card_le_sumsAbove {B : Finset ℕ} {w : ℕ → ℚ} (hw : FreimanFunctionOn B w)
    {H : ℕ → ℚ} (hH : StrictMono H) {F : ℕ → Finset ℕ} (hF : ∀ i, ∀ y ∈ F i, y ∈ B ∧ w y = H i)
    (bs : List Bool) (i j : ℕ) :
    ((Certificates.Row0Planes.cells i j bs).map fun c => (F c.1 + F c.2).card).sum ≤
      (sumsAbove B w (H i + H j)).card := by
  classical
  have hV (i j : ℕ) : F i + F j ⊆ sumsAbove B w (H i + H j) := by
    intro s hs
    obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_add.mp hs
    obtain ⟨hyB, hyH⟩ := hF i y hy
    obtain ⟨hzB, hzH⟩ := hF j z hz
    exact Finset.mem_filter.mpr ⟨Finset.add_mem_add hyB hzB, y, hyB, z, hzB, rfl,
      by rw [hyH, hzH]⟩
  have hmono {h h' : ℚ} (hle : h ≤ h') : sumsAbove B w h' ⊆ sumsAbove B w h := by
    intro s hs
    obtain ⟨hs, y, hy, z, hz, hyz, hh⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨hs, y, hy, z, hz, hyz, hle.trans hh⟩
  induction bs generalizing i j with
  | nil =>
    simpa [Certificates.Row0Planes.cells] using Finset.card_le_card (hV i j)
  | cons b bs ih =>
    set i' := cond b (i + 1) i
    set j' := cond b j (j + 1)
    have hlt : H i + H j < H i' + H j' := by
      have hi := hH (Nat.lt_succ_self i)
      have hj := hH (Nat.lt_succ_self j)
      cases b <;> simp only [i', j', Bool.cond_false, Bool.cond_true] <;> linarith
    have hdisj : Disjoint (F i + F j) (sumsAbove B w (H i' + H j')) := by
      rw [Finset.disjoint_left]
      intro s hs hs'
      obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_add.mp hs
      obtain ⟨-, y', hy', z', hz', hsum, hh⟩ := Finset.mem_filter.mp hs'
      obtain ⟨hyB, hyH⟩ := hF i y hy
      obtain ⟨hzB, hzH⟩ := hF j z hz
      have := hw hyB hzB hy' hz' hsum.symm
      rw [hyH, hzH] at this
      linarith
    have hsub : (F i + F j) ∪ sumsAbove B w (H i' + H j') ⊆ sumsAbove B w (H i + H j) :=
      Finset.union_subset (hV i j) (hmono hlt.le)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at hcard
    have hrest := ih i' j'
    change (F i + F j).card +
      ((Certificates.Row0Planes.cells i' j' bs).map fun c => (F c.1 + F c.2).card).sum ≤ _
    omega

/-- The pair sums of `B` above any height lie in `B + B`. -/
theorem sumsAbove_card_le (B : Finset ℕ) (w : ℕ → ℚ) (h : ℚ) :
    (sumsAbove B w h).card ≤ (B + B).card := by
  classical
  exact Finset.card_le_card (Finset.filter_subset _ _)

end Erdos361.Row0
