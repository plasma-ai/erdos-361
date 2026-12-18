module

public import Erdos361.Certificates.T4Generator.EarlyTopData
public import Erdos361.UpperBound.General.Labels
public import Erdos361.UpperBound.Rows.Row19.Families

import Erdos361.UpperBound.General.HalfWord
import Erdos361.UpperBound.General.LabelRows
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Outer.Kneser
import Erdos361.UpperBound.Rows.Row19.Windows
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The early-top rows

The early-top row is `z_0 ≤ u/4`. Suppose the top window at the cutoff `s` carries more
than a quarter of the scale `a`. The fourfold half-word cap then has an order `e ≡ 3 mod 4`, the
top support `A` has `(e + 1)/4` labels, `A + A` has `(e - 1)/2`, and the top fibers miss less
than a quarter of one fiber in all. Since the order is bounded it is eventually fixed, and every
label of `A + A` has a tail from `2 s - 3 a/2`.

The label masses then bound the profile: `e P(s)` is at most the sum of `s - λ_r` over the
positive-mass labels, and the labels with least scale below `t` form a set `L ∋ 0` whose
`h`-fold sums, for `h t ≤ 1 - 2 s + 3 l/2`, avoid the complement of the tails, and whose
`j`-fold sums, for `j t ≤ s`, stay in `A`. Kneser bounds `|L|` through the stabilizer of each
sum. Integrated over the checked pieces of `[l, s]`, this gives the saturated top bound, which
`earlyTopEntries_ok` shows is at most the benchmark. -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row19

open Erdos361.Certificates Erdos361.Certificates.T4Generator
open OpenMathAgents (sumFinset mem_sumFinset_iff subFin)

/-! ### Ultrafilter choices -/

/-- Along an ultrafilter, an eventual witness below a bound can be fixed. -/
theorem exists_eventually_of_bounded {U : Ultrafilter ℕ} {p : ℕ → ℕ → Prop} {E : ℕ}
    (h : ∀ᶠ n in U, ∃ e ≤ E, p n e) : ∃ e ≤ E, ∀ᶠ n in U, p n e := by
  by_contra! hno
  have hall : ∀ᶠ n in U, ∀ e ∈ Finset.range (E + 1), ¬ p n e :=
    (Filter.eventually_all_finset _).mpr fun e he =>
      hno e (Nat.lt_succ_iff.mp (Finset.mem_range.mp he))
  obtain ⟨n, ⟨e, he, hpe⟩, hn⟩ := (h.and hall).exists
  exact hn e (Finset.mem_range.mpr (Nat.lt_succ_of_le he)) hpe

/-- Along an ultrafilter, a function into a finite type is eventually constant. -/
theorem exists_eventually_eq {α : Type*} [Finite α] (U : Ultrafilter ℕ) (f : ℕ → α) :
    ∃ c, ∀ᶠ n in U, f n = c := by
  by_contra! hno
  obtain ⟨n, hn⟩ := (Filter.eventually_all.mpr hno).exists
  exact hn (f n) rfl

/-! ### Kneser caps -/

/-- **Kneser cap of a containing set.** If `h` copies of `L ∋ 0` sum into `C`, which misses
`β`, then the stabilizer `H` of the sum misses `β`, has at most `|C|` elements, and `L` meets at
most `1 + (⌊|C|/|H|⌋ - 1)/h` of its cosets. -/
theorem card_le_wordCap {e : ℕ} [NeZero e] {L C : Finset (ZMod e)} (hL : (0 : ZMod e) ∈ L)
    {h : ℕ} (hh : 1 ≤ h) (hsub : sumFinset (fun _ : Fin h => L) ⊆ C) {β : ZMod e}
    (hβ : β ∉ C) :
    ∃ H : AddSubgroup (ZMod e), β ∉ H ∧ Nat.card H ≤ C.card ∧
      L.card ≤ Nat.card H * (1 + (C.card / Nat.card H - 1) / h) := by
  classical
  set W := sumFinset (fun _ : Fin h => L)
  set H := OpenMathAgents.addStab W
  set η := (subFin H).card
  have hη : η = Nat.card H := by
    simp only [η, subFin, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hηpos : 0 < η := Finset.card_pos.mpr (OpenMathAgents.subFin_nonempty H)
  have hW0 : (0 : ZMod e) ∈ W :=
    (mem_sumFinset_iff _ _).mpr ⟨fun _ => 0, fun _ => hL, by simp⟩
  have hHW : subFin H ⊆ W := by
    intro g hg
    have hstab : g +ᵥ W = W := (OpenMathAgents.mem_subFin H g).mp hg
    rw [← hstab]
    exact Finset.mem_vadd_finset.mpr ⟨0, hW0, by simp⟩
  have hβH : β ∉ H := fun hb => hβ (hsub (hHW ((OpenMathAgents.mem_subFin H β).mpr hb)))
  obtain ⟨j, hj⟩ : ∃ j, (L + subFin H).card = j * η := ⟨_, OpenMathAgents.card_add_subFin L H⟩
  obtain ⟨w, hw⟩ : ∃ w, W.card = w * η := ⟨_, OpenMathAgents.card_of_le_addStab le_rfl⟩
  have hkneser := OpenMathAgents.kneser_multi h hh (fun _ : Fin h => L) (fun _ => ⟨0, hL⟩)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hkneser
  change h * (L + subFin H).card ≤ W.card + (h - 1) * η at hkneser
  rw [hj, hw] at hkneser
  have hWC : w * η ≤ C.card := hw ▸ Finset.card_le_card hsub
  have hwK : w ≤ C.card / η := (Nat.le_div_iff_mul_le hηpos).mpr hWC
  have hLH : L ⊆ L + subFin H := fun u hu =>
    Finset.mem_add.mpr ⟨u, hu, 0, OpenMathAgents.zero_mem_subFin H, add_zero _⟩
  have hLj : L.card ≤ j * η := hj ▸ Finset.card_le_card hLH
  have hj1 : 1 ≤ j := by
    by_contra hj0
    have := Finset.card_pos.mpr ⟨0, hLH hL⟩
    rw [hj, show j = 0 by omega, Nat.zero_mul] at this
    exact Nat.lt_irrefl 0 this
  have hmain : h * j ≤ w + (h - 1) := by
    apply Nat.le_of_mul_le_mul_right _ hηpos
    calc h * j * η = h * (j * η) := Nat.mul_assoc _ _ _
      _ ≤ w * η + (h - 1) * η := hkneser
      _ = (w + (h - 1)) * η := (Nat.add_mul _ _ _).symm
  have hjj : h * (j - 1) + h = h * j := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hj1]
  have hjb : j - 1 ≤ (C.card / η - 1) / h := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    rw [Nat.mul_comm]
    omega
  refine ⟨H, hβH, hη ▸ (Finset.card_le_card hHW).trans (Finset.card_le_card hsub), ?_⟩
  rw [← hη]
  calc L.card ≤ j * η := hLj
    _ = η * j := Nat.mul_comm _ _
    _ ≤ η * (1 + (C.card / η - 1) / h) := Nat.mul_le_mul_left _ (by omega)

/-- The fold of `topCap` is at least its initial value. -/
theorem le_foldl_topCap (r h : ℕ) : ∀ (ds : List ℕ) (acc : ℕ),
    acc ≤ ds.foldl (fun acc d =>
      if Nat.ble d r then Nat.max acc (d * (1 + (r / d - 1) / h)) else acc) acc
  | [], _ => le_rfl
  | d :: ds, acc => by
    refine le_trans ?_ (le_foldl_topCap r h ds _)
    dsimp only
    split
    · exact Nat.le_max_left _ _
    · exact le_rfl

/-- Each admissible stabilizer size contributes its Kneser cap to `topCap`. -/
theorem le_topCap {ds : List ℕ} {d r h : ℕ} (hd : d ∈ ds) (hdr : d ≤ r) :
    d * (1 + (r / d - 1) / h) ≤ topCap ds r h := by
  unfold topCap
  generalize (0 : ℕ) = acc
  induction ds generalizing acc with
  | nil => simp at hd
  | cons x ds ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hd with rfl | hd
    · refine le_trans ?_ (le_foldl_topCap r h ds _)
      simp only [show Nat.ble d r = true from Nat.ble_eq.mpr hdr, ite_true]
      exact Nat.le_max_right _ _
    · exact ih hd _

/-- The fold of `topLargeCap` is at least its initial value. -/
theorem le_foldl_topLargeCap (r : NQ) (h : ℕ) : ∀ (qs : List ℕ) (acc : NQ),
    (acc.val : ℝ) ≤ (qs.foldl (fun acc q =>
      if q % 2 == 1 && Nat.ble 9 q && 420 % q != 0 then
        NQ.max acc ⟨1 + (NQ.floorNat (NQ.nsmul q r) - 1) / h, q - 1⟩
      else acc) acc).val
  | [], _ => le_rfl
  | q :: qs, acc => by
    refine le_trans ?_ (le_foldl_topLargeCap r h qs _)
    dsimp only
    split
    · rw [NQ.val_max]
      exact_mod_cast le_max_left _ _
    · exact le_rfl

/-- Each admissible quotient order in the list contributes its rounded cap to the fold. -/
theorem le_foldl_topLargeCap_of_mem {r : NQ} {h q : ℕ} (hodd : q % 2 = 1) (h9 : 9 ≤ q)
    (hd : ¬ q ∣ 420) : ∀ (qs : List ℕ) (acc : NQ), q ∈ qs →
    (((⟨1 + (NQ.floorNat (NQ.nsmul q r) - 1) / h, q - 1⟩ : NQ).val : ℚ) : ℝ) ≤
      (qs.foldl (fun acc q =>
        if q % 2 == 1 && Nat.ble 9 q && 420 % q != 0 then
          NQ.max acc ⟨1 + (NQ.floorNat (NQ.nsmul q r) - 1) / h, q - 1⟩
        else acc) acc).val
  | [], _, hmem => by simp at hmem
  | x :: qs, acc, hmem => by
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hmem with hx | hmem
    · subst hx
      refine le_trans ?_ (le_foldl_topLargeCap r h qs _)
      have hcond : (q % 2 == 1 && Nat.ble 9 q && 420 % q != 0) = true := by
        simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq, bne_iff_ne, ne_eq]
        exact ⟨⟨hodd, h9⟩, fun h0 => hd (Nat.dvd_of_mod_eq_zero h0)⟩
      simp only [hcond, ite_true, NQ.val_max]
      exact_mod_cast le_max_right _ _
    · exact le_foldl_topLargeCap_of_mem hodd h9 hd qs _ hmem

/-- Each admissible quotient order below `51` contributes its rounded cap to `topLargeCap`. -/
theorem le_topLargeCap {r : NQ} {h q : ℕ} (hq : q < 51) (hodd : q % 2 = 1) (h9 : 9 ≤ q)
    (hd : ¬ q ∣ 420) :
    ((1 + (NQ.floorNat (NQ.nsmul q r) - 1) / h : ℕ) : ℝ) / q ≤ (topLargeCap r h).val := by
  have hqpos : 0 < q := by omega
  have hterm : (((⟨1 + (NQ.floorNat (NQ.nsmul q r) - 1) / h, q - 1⟩ : NQ).val : ℚ) : ℝ) =
      ((1 + (NQ.floorNat (NQ.nsmul q r) - 1) / h : ℕ) : ℝ) / q := by
    simp only [NQ.val, NQ.den, Nat.succ_eq_add_one, Nat.sub_add_cancel hqpos]
    push_cast
    ring
  rw [← hterm]
  exact le_foldl_topLargeCap_of_mem hodd h9 hd _ _ (List.mem_range.mpr hq)

/-- The initial value of `topLargeCap` is `r/h + (h - 1)/(51 h)`. -/
theorem le_topLargeCap_init {r : NQ} {h : ℕ} (hh : 1 ≤ h) :
    (r.val : ℝ) / h + ((h : ℝ) - 1) / (51 * h) ≤ (topLargeCap r h).val := by
  have hinit : ((NQ.add (NQ.divNat r h) ⟨h - 1, 51 * h - 1⟩).val : ℝ) =
      (r.val : ℝ) / h + ((h : ℝ) - 1) / (51 * h) := by
    rw [NQ.val_add, NQ.val_divNat]
    simp only [NQ.val, NQ.den, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ 51 * h)]
    push_cast [Nat.cast_sub hh]
    ring
  rw [← hinit]
  exact le_foldl_topLargeCap r h _ _

/-- **Large-order cap.** At an odd order `e`, a stabilizer of size `d ≤ K` whose index `q` does
not divide `420` gives a Kneser cap of at most `e` times `topLargeCap r h`, if `K ≤ r e`. -/
theorem kneserCap_le_large {e d K h : ℕ} {r : NQ} (hd : d ∣ e) (hdpos : 0 < d) (hdK : d ≤ K)
    (hodd : e % 2 = 1) (hq : ¬ (e / d) ∣ 420) (hh : 1 ≤ h) (hK : (K : ℝ) ≤ r.val * e) :
    ((d * (1 + (K / d - 1) / h) : ℕ) : ℝ) ≤ e * (topLargeCap r h).val := by
  obtain ⟨q, rfl⟩ := hd
  rw [Nat.mul_div_cancel_left q hdpos] at hq
  have hqodd : q % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one q with h0 | h1
    · rw [Nat.mul_mod, h0, Nat.mul_zero, Nat.zero_mod] at hodd
      omega
    · exact h1
  have hq9 : 9 ≤ q := by
    by_contra hlt
    interval_cases q <;> simp_all
  have hN : 1 ≤ K / d := (Nat.le_div_iff_mul_le hdpos).mpr (by omega)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hdpos
  have hNq : ((K / d : ℕ) : ℝ) ≤ q * r.val := by
    have h1 : ((K / d : ℕ) : ℝ) * d ≤ K := by exact_mod_cast Nat.div_mul_le_self K d
    have h2 : (K : ℝ) ≤ r.val * (d * q) := by exact_mod_cast hK
    nlinarith
  suffices hmain : ((1 + (K / d - 1) / h : ℕ) : ℝ) ≤ q * (topLargeCap r h).val by
    push_cast at hmain ⊢
    nlinarith
  rcases Nat.lt_or_ge q 51 with hq51 | hq51
  · have hfloor : K / d ≤ NQ.floorNat (NQ.nsmul q r) := by
      rw [NQ.floorNat_eq, NQ.val_nsmul]
      exact Nat.le_floor (by exact_mod_cast hNq)
    have hle : 1 + (K / d - 1) / h ≤ 1 + (NQ.floorNat (NQ.nsmul q r) - 1) / h :=
      Nat.add_le_add_left (Nat.div_le_div_right (Nat.sub_le_sub_right hfloor 1)) 1
    have hcap := le_topLargeCap (r := r) (h := h) hq51 hqodd hq9 hq
    have hq' : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    rw [div_le_iff₀ hq'] at hcap
    calc ((1 + (K / d - 1) / h : ℕ) : ℝ)
        ≤ ((1 + (NQ.floorNat (NQ.nsmul q r) - 1) / h : ℕ) : ℝ) := by exact_mod_cast hle
      _ ≤ (topLargeCap r h).val * q := hcap
      _ = q * (topLargeCap r h).val := mul_comm _ _
  · have hcap := le_topLargeCap_init (r := r) hh
    have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
    have hq' : (51 : ℝ) ≤ q := by exact_mod_cast hq51
    have hdiv : (((K / d - 1) / h : ℕ) : ℝ) ≤ ((K / d : ℕ) - 1 : ℝ) / h := by
      have := Nat.cast_div_le (α := ℝ) (m := K / d - 1) (n := h)
      rwa [Nat.cast_sub hN, Nat.cast_one] at this
    have hstep : ((K / d : ℕ) - 1 : ℝ) / h ≤ (q * r.val - 1) / h :=
      div_le_div_of_nonneg_right (by linarith) (by linarith)
    have hfrac : ((h : ℝ) - 1) / h ≤ q * (((h : ℝ) - 1) / (51 * h)) := by
      rw [show q * (((h : ℝ) - 1) / (51 * h)) = (q / 51) * (((h : ℝ) - 1) / h) by
        field_simp]
      have : (0 : ℝ) ≤ ((h : ℝ) - 1) / h := div_nonneg (by linarith) (by linarith)
      nlinarith
    have hsplit : 1 + (q * (r.val : ℝ) - 1) / h = q * ((r.val : ℝ) / h) + ((h : ℝ) - 1) / h := by
      field_simp
      ring
    push_cast
    calc 1 + (((K / d - 1) / h : ℕ) : ℝ) ≤ 1 + (q * (r.val : ℝ) - 1) / h := by linarith
      _ = q * ((r.val : ℝ) / h) + ((h : ℝ) - 1) / h := hsplit
      _ ≤ q * ((r.val : ℝ) / h + ((h : ℝ) - 1) / (51 * h)) := by nlinarith
      _ ≤ q * (topLargeCap r h).val := by gcongr

/-! ### Pieces -/

/-- Every piece of a valid chain has a positive length. -/
theorem topChain_lt {s lo : NQ} : ∀ {reach : NQ} {ps : List TopPiece},
    topChainOK s lo reach ps = true → ∀ p ∈ ps, (p.lo.val : ℝ) < p.hi.val
  | _, [], _, p, hp => by simp at hp
  | _, q :: ps, h, p, hp => by
    simp only [topChainOK, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨-, hlt⟩, -⟩, -⟩, -⟩, -⟩, hrest⟩ := h
    rcases List.mem_cons.mp hp with rfl | hp
    · exact_mod_cast (NQ.lt_iff _ _).mp hlt
    · exact topChain_lt hrest p hp

/-- **Covering by pieces.** Above the start of a valid chain, the width from `y` to `s` is at
most the total length of the pieces that end above `y`. -/
theorem sub_le_pieces {s lo : NQ} : ∀ {reach : NQ} {ps : List TopPiece},
    topChainOK s lo reach ps = true → ∀ y : ℝ, (reach.val : ℝ) ≤ y →
      (s.val : ℝ) - y ≤
        (ps.map fun p => ((p.hi.val : ℝ) - p.lo.val) * if y < p.hi.val then 1 else 0).sum
  | reach, [], h, y, hy => by
    have := cast_le h
    simp only [List.map_nil, List.sum_nil]
    linarith
  | reach, p :: ps, h, y, hy => by
    have hlt := topChain_lt h
    simp only [topChainOK, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hle₁, hle₂⟩, -⟩, -⟩, -⟩, -⟩, -⟩, h⟩ := h
    have hlo : (p.lo.val : ℝ) = reach.val := le_antisymm (cast_le hle₁) (cast_le hle₂)
    have hp := hlt p List.mem_cons_self
    have hrest : ∀ q ∈ ps, (0 : ℝ) ≤ q.hi.val - q.lo.val := fun q hq =>
      sub_nonneg.mpr (hlt q (List.mem_cons_of_mem _ hq)).le
    simp only [List.map_cons, List.sum_cons]
    by_cases hy' : y < p.hi.val
    · have ih := sub_le_pieces h p.hi.val le_rfl
      have hmono : (ps.map fun q => ((q.hi.val : ℝ) - q.lo.val) *
            if (p.hi.val : ℝ) < q.hi.val then 1 else 0).sum ≤
          (ps.map fun q => ((q.hi.val : ℝ) - q.lo.val) * if y < q.hi.val then 1 else 0).sum := by
        apply List.sum_le_sum
        intro q hq
        refine mul_le_mul_of_nonneg_left ?_ (hrest q hq)
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (hy'.trans h1) h2
        · exact zero_le_one
        · exact le_rfl
      simp only [hy', ite_true, mul_one]
      linarith
    · have ih := sub_le_pieces h y (le_of_not_gt hy')
      simp only [hy', ite_false, mul_zero, zero_add]
      exact ih

/-- The value of `topIntegral` over a valid chain. -/
theorem topIntegral_val (f : TopPiece → NQ) : ∀ {ps : List TopPiece},
    (∀ p ∈ ps, (p.lo.val : ℝ) < p.hi.val) →
      ((topIntegral f ps).val : ℝ) =
        (ps.map fun p => ((p.hi.val : ℝ) - p.lo.val) * (f p).val).sum
  | [], _ => by simp [topIntegral, NQ.val_ofNat]
  | p :: ps, h => by
    have hp := h p List.mem_cons_self
    rw [topIntegral, NQ.val_add, NQ.val_mul, NQ.val_tsub, List.map_cons, List.sum_cons]
    push_cast
    rw [max_eq_left (by linarith), topIntegral_val f fun q hq => h q (List.mem_cons_of_mem _ hq)]

/-- Summing the covering over a finite set of labels. -/
theorem sum_sub_le_pieces {s lo reach : NQ} {ps : List TopPiece}
    (h : topChainOK s lo reach ps = true) {ι : Type*} (Q : Finset ι) (y : ι → ℝ)
    (hy : ∀ r ∈ Q, (reach.val : ℝ) ≤ y r) :
    ∑ r ∈ Q, ((s.val : ℝ) - y r) ≤
      (ps.map fun p => ((p.hi.val : ℝ) - p.lo.val) * (Q.filter fun r => y r < p.hi.val).card).sum := by
  classical
  have hswap : ∀ qs : List TopPiece, ∑ r ∈ Q, (qs.map fun p => ((p.hi.val : ℝ) - p.lo.val) *
      if y r < p.hi.val then 1 else 0).sum =
        (qs.map fun p => ((p.hi.val : ℝ) - p.lo.val) * (Q.filter fun r => y r < p.hi.val).card).sum := by
    intro qs
    induction qs with
    | nil => simp
    | cons q qs ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_boole, ih]
  rw [← hswap]
  exact Finset.sum_le_sum fun r hr => sub_le_pieces h (y r) (hy r hr)

/-! ### The saturated top -/

/-- The labels modulo `e` of the top window `W(T)` of period `x`. -/
noncomputable def topLabels (S : AddSubmonoid ℕ) (x T e : ℕ) : Finset (ZMod e) :=
  (rowResidues S x T).image (ZMod.cast : ZMod x → ZMod e)

/-- The saturated fourfold top at the order `e`: the top labels `A ∋ 0` number `(e + 1)/4`, the
doubled labels `D = A + A` number `(e - 1)/2` with the target outside `D + D`, and any two top
fibers miss at most `(N - 1)/(2 N)` of one fiber. -/
structure TopSaturated (S : AddSubmonoid ℕ) (n x T N e : ℕ) : Prop where
  pos : 0 < e
  dvd : e ∣ x
  not_dvd : ¬ e ∣ n
  zero_mem : 0 ∈ topLabels S x T e
  miss : (n : ZMod e) ∉ topLabels S x T e + topLabels S x T e +
    (topLabels S x T e + topLabels S x T e)
  card : 4 * (topLabels S x T e).card = e + 1
  card_add : 2 * (topLabels S x T e + topLabels S x T e).card + 1 = e
  holes : ∀ α ∈ topLabels S x T e, ∀ α' ∈ topLabels S x T e,
    2 * N * (windowHoles S x e T α + windowHoles S x e T α') ≤ (N - 1) * (x / e)

/-- **Saturated fourfold top, finite form.** If the top window holds more than a quarter of the
period, with `x ≤ N (4 |R| - x)`, the fourfold half-word cap is saturated at an order
`e ≤ N`. -/
theorem fourfold_saturated {S : AddSubmonoid ℕ} {n x T N : ℕ} (hxS : x ∈ S) (hx : 0 < x)
    (hn : n ∉ S) (h420 : 420 ∣ n) (hbudget : 4 * T + 1 ≤ n + x)
    (hR : x < 4 * (rowResidues S x T).card)
    (hN : x ≤ N * (4 * (rowResidues S x T).card - x)) :
    ∃ e ≤ N, TopSaturated S n x T N e := by
  classical
  obtain ⟨e, he, hex, hne, h0, -, hmiss, hlo, hhi, -, hcard, -⟩ :=
    halfWordWindowCap (U := T) (V := T) (m := 1) hxS hx hn (by decide) le_rfl (by omega)
  set A := topLabels S x T e with hA
  have hmissA : (n : ZMod e) ∉ A + A + (A + A) := by simpa [A, topLabels, Fin.sum_univ_one] using hmiss
  have hlow : 1 + (A.card + A.card - 2) ≤ (A + A).card := by
    simpa [A, topLabels, Fin.sum_univ_one] using hlo
  have hhigh : 2 * (A + A).card + halfWordFixedPointCorrection e n ≤ e := by
    simpa [A, topLabels, Fin.sum_univ_one] using hhi
  change (rowResidues S x T).card ≤ A.card * (x / e) at hcard
  have hnE : Even n := even_iff_two_dvd.mpr ((by norm_num : 2 ∣ 420).trans h420)
  have hA0 : 0 < A.card := Finset.card_pos.mpr ⟨0, h0⟩
  set k := x / e with hk
  have hxk : e * k = x := Nat.mul_div_cancel' hex
  set R := (rowResidues S x T).card with hRdef
  have h4A : e < 4 * A.card := by
    by_contra hle
    have : 4 * R ≤ e * k := by
      calc 4 * R ≤ 4 * (A.card * k) := Nat.mul_le_mul_left 4 hcard
        _ = (4 * A.card) * k := (Nat.mul_assoc _ _ _).symm
        _ ≤ e * k := Nat.mul_le_mul_right k (by omega)
    omega
  have hodd : ¬ Even e := by
    intro hev
    have hf : halfWordFixedPointCorrection e n = 2 := by
      simp [halfWordFixedPointCorrection, Nat.not_odd_iff_even.mpr hev, hnE]
    omega
  have hf : halfWordFixedPointCorrection e n = 1 := by
    simp [halfWordFixedPointCorrection, Nat.not_even_iff_odd.mp hodd]
  have h4 : 4 * A.card = e + 1 := by omega
  have h2 : 2 * (A + A).card + 1 = e := by omega
  -- The holes of the top fibers make up `|A| k - |R|`.
  have hsum := Shared.sum_card_windowFiber (T := T) hxS hx hex
  change ∑ α ∈ A, (windowFiber S x e T α).card = R at hsum
  have hfib (α : ZMod e) : (windowFiber S x e T α).card ≤ k :=
    Shared.card_windowFiber_le_div he hex T α
  have hholes : ∑ α ∈ A, windowHoles S x e T α + R = A.card * k := by
    rw [← hsum, ← Finset.sum_add_distrib]
    simp only [windowHoles]
    rw [Finset.sum_congr rfl fun α _ => Nat.sub_add_cancel (hfib α)]
    simp
  have hone (α : ZMod e) (hα : α ∈ A) : windowHoles S x e T α ≤ ∑ β ∈ A, windowHoles S x e T β :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hα
  have hkx : k ≤ x := by rw [← hxk]; exact Nat.le_mul_of_pos_left k he
  have hR4 : 4 * R ≤ x + k := by
    have : 4 * (A.card * k) = x + k := by rw [← Nat.mul_assoc, h4, Nat.add_mul, hxk, one_mul]
    omega
  have heN : e ≤ N := by
    have hD : 0 < 4 * R - x := by omega
    have : e * (4 * R - x) ≤ N * (4 * R - x) := by
      calc e * (4 * R - x) ≤ e * k := Nat.mul_le_mul_left e (by omega)
        _ = x := hxk
        _ ≤ N * (4 * R - x) := hN
    exact Nat.le_of_mul_le_mul_right this hD
  refine ⟨e, heN, he, hex, hne, h0, hmissA, h4, h2, fun α hα α' hα' => ?_⟩
  set H := ∑ β ∈ A, windowHoles S x e T β
  have h1 := hone α hα
  have h2' := hone α' hα'
  -- `4 H = x + k - 4 R ≤ k - x / N`, so two fibers miss at most `(N - 1) k / (2 N)`.
  have h4H : 4 * H + 4 * R = x + k := by
    have : 4 * (A.card * k) = x + k := by rw [← Nat.mul_assoc, h4, Nat.add_mul, hxk, one_mul]
    omega
  zify [hR.le] at hN h4H hkx ⊢
  have hN1 : (1 : ℤ) ≤ N := by
    have : (e : ℤ) ≤ N := by exact_mod_cast heN
    have : (0 : ℤ) < e := by exact_mod_cast he
    omega
  push_cast [Nat.cast_sub (show 1 ≤ N by exact_mod_cast hN1)]
  nlinarith

/-! ### Piece caps -/

/-- Every piece of a valid chain has positive arities, `h r + 2 s ≤ 1 + 3 l/2` and `j r ≤ s` at
its right end `r`. -/
theorem topChain_piece {s lo : NQ} : ∀ {reach : NQ} {ps : List TopPiece},
    topChainOK s lo reach ps = true → ∀ p ∈ ps, 0 < p.long ∧ 0 < p.short ∧
      (p.long : ℝ) * p.hi.val + 2 * s.val ≤ 1 + 3 * lo.val / 2 ∧
      (p.short : ℝ) * p.hi.val ≤ s.val
  | _, [], _, p, hp => by simp at hp
  | _, q :: ps, h, p, hp => by
    simp only [topChainOK, Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨⟨⟨⟨⟨-, hlong⟩, hshort⟩, hh⟩, hj⟩, hrest⟩ := h
    rcases List.mem_cons.mp hp with rfl | hp
    · refine ⟨hlong, hshort, ?_, ?_⟩
      · have h := cast_le hh
        rw [NQ.val_add, NQ.val_nsmul, NQ.val_nsmul, NQ.val_add, NQ.val_ofNat, NQ.val_divNat,
          NQ.val_nsmul] at h
        push_cast at h
        linarith
      · have h := cast_le hj
        rw [NQ.val_nsmul] at h
        push_cast at h
        linarith
    · exact topChain_piece hrest p hp

/-- A stabilizer that misses the target class `n₀` has an admissible size: a proper divisor of
`e` whose index does not divide `gcd n₀ e`. -/
theorem card_mem_topDivisors {e n₀ : ℕ} [NeZero e] {H : AddSubgroup (ZMod e)}
    (hH : (n₀ : ZMod e) ∉ H) (hlt : Nat.card H < e) :
    0 < Nat.card H ∧ Nat.card H ∣ e ∧ Nat.card H ∈ topDivisors e (Nat.gcd n₀ e) ∧
      ¬ (e / Nat.card H) ∣ Nat.gcd n₀ e := by
  have hmul : Nat.card H * H.index = e := by rw [AddSubgroup.card_mul_index, Nat.card_zmod]
  have hpos : 0 < Nat.card H := Nat.card_pos
  have hidx : e / Nat.card H = H.index := Nat.div_eq_of_eq_mul_right hpos hmul.symm
  have hnd : ¬ H.index ∣ Nat.gcd n₀ e := fun h =>
    hH ((natCast_mem_iff_index_dvd H n₀).mpr (h.trans (Nat.gcd_dvd_left _ _)))
  refine ⟨hpos, ⟨H.index, hmul.symm⟩, ?_, by rw [hidx]; exact hnd⟩
  simp only [topDivisors, List.mem_filter, List.mem_range, Bool.and_eq_true, bne_iff_ne, ne_eq,
    beq_iff_eq]
  refine ⟨hlt, ⟨hpos.ne', Nat.mod_eq_zero_of_dvd ⟨H.index, hmul.symm⟩⟩, ?_⟩
  rw [hidx]
  exact fun h => hnd (Nat.dvd_of_mod_eq_zero h)

/-- **Saturated piece cap, finite form.** Let `A ∋ 0` hold `(e + 1)/4` labels modulo `e`, with
`D = A + A` of size `(e - 1)/2` and the class `b` of the target `n₀` outside `D + D`. A set
`L ∋ 0` inside `A` whose `j`-fold sums stay in `A`, and whose `h`-fold sums `ν` keep `b - ν`
outside `D`, has at most `topRate` labels at the orders below `200`, and at most `e` times
`topLargeRate` from `200`. -/
theorem card_le_topRate {e n₀ : ℕ} [NeZero e] {A L : Finset (ZMod e)} {p : TopPiece}
    (h420 : 420 ∣ n₀) (hA0 : 0 ∈ A) (hmiss : (n₀ : ZMod e) ∉ A + A + (A + A))
    (h4 : 4 * A.card = e + 1) (h2 : 2 * (A + A).card + 1 = e)
    (hL0 : 0 ∈ L) (hLA : L ⊆ A) (hh : 1 ≤ p.long) (hj : 1 ≤ p.short)
    (hshort : sumFinset (fun _ : Fin p.short => L) ⊆ A)
    (hlong : ∀ ν ∈ sumFinset (fun _ : Fin p.long => L), (n₀ : ZMod e) - ν ∉ A + A) :
    (e < 200 → L.card ≤ topRate e (topDivisors e (Nat.gcd n₀ e)) p) ∧
      (200 ≤ e → (L.card : ℝ) ≤ e * (topLargeRate p).val) := by
  classical
  set b : ZMod e := (n₀ : ZMod e)
  set C := (A + A)ᶜ.image fun δ => b - δ
  have hC : C.card = (e + 1) / 2 := by
    rw [Finset.card_image_of_injective _ (sub_right_injective), Finset.card_compl, ZMod.card]
    omega
  have hbC : b ∉ C := by
    simp only [C, Finset.mem_image, Finset.mem_compl, not_exists, not_and]
    intro δ hδ hb
    rw [sub_eq_self.mp hb] at hδ
    exact hδ (by simpa using Finset.add_mem_add hA0 hA0)
  have hlongC : sumFinset (fun _ : Fin p.long => L) ⊆ C := fun ν hν =>
    Finset.mem_image.mpr ⟨b - ν, Finset.mem_compl.mpr (hlong ν hν), sub_sub_cancel b ν⟩
  have hbA : b ∉ A := fun hb => hmiss (by
    simpa using Finset.add_mem_add (Finset.add_mem_add hb hA0) (Finset.add_mem_add hA0 hA0))
  obtain ⟨H₁, hb₁, hd₁, hL₁⟩ := card_le_wordCap hL0 hh hlongC hbC
  obtain ⟨H₂, hb₂, hd₂, hL₂⟩ := card_le_wordCap hL0 hj hshort hbA
  have hLA' : L.card ≤ A.card := Finset.card_le_card hLA
  have hA : A.card = (e + 1) / 4 := by omega
  rw [hC] at hd₁ hL₁
  rw [hA] at hd₂ hL₂ hLA'
  obtain ⟨hp₁, hdvd₁, hm₁, hq₁⟩ := card_mem_topDivisors hb₁ (by omega)
  obtain ⟨hp₂, hdvd₂, hm₂, hq₂⟩ := card_mem_topDivisors hb₂ (by omega)
  refine ⟨fun _ => ?_, fun h200 => ?_⟩
  · exact Nat.le_min.mpr ⟨hLA', Nat.le_min.mpr
      ⟨hL₁.trans (le_topCap hm₁ hd₁), hL₂.trans (le_topCap hm₂ hd₂)⟩⟩
  have hodd : e % 2 = 1 := by omega
  have hgcd : Nat.gcd e 420 ∣ Nat.gcd n₀ e :=
    Nat.dvd_gcd ((Nat.gcd_dvd_right e 420).trans h420) (Nat.gcd_dvd_left e 420)
  have hq420 {d : ℕ} (hd : d ∣ e) (hq : ¬ (e / d) ∣ Nat.gcd n₀ e) : ¬ (e / d) ∣ 420 :=
    fun h => hq ((Nat.dvd_gcd (Nat.div_dvd_of_dvd hd) h).trans hgcd)
  have he : (200 : ℝ) ≤ e := by exact_mod_cast h200
  have hc₁ := kneserCap_le_large (r := ⟨201, 399⟩) hdvd₁ hp₁ hd₁ hodd (hq420 hdvd₁ hq₁) hh (by
    have : (((e + 1) / 2 : ℕ) : ℝ) ≤ ((e : ℝ) + 1) / 2 := by
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast Nat.div_mul_le_self (e + 1) 2
    simp only [NQ.val, NQ.den]
    push_cast
    linarith)
  have hc₂ := kneserCap_le_large (r := ⟨201, 799⟩) hdvd₂ hp₂ hd₂ hodd (hq420 hdvd₂ hq₂) hj (by
    have : (((e + 1) / 4 : ℕ) : ℝ) ≤ ((e : ℝ) + 1) / 4 := by
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast Nat.div_mul_le_self (e + 1) 4
    simp only [NQ.val, NQ.den]
    push_cast
    linarith)
  have hc₀ : (L.card : ℝ) ≤ e * ((⟨201, 799⟩ : NQ).val : ℝ) := by
    have : (L.card : ℝ) ≤ ((e : ℝ) + 1) / 4 := by
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast (Nat.mul_le_mul_right 4 hLA').trans (Nat.div_mul_le_self (e + 1) 4)
    simp only [NQ.val, NQ.den]
    push_cast
    linarith
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  unfold topLargeRate
  rw [NQ.val_min, NQ.val_min, Rat.cast_min, Rat.cast_min, mul_min_of_nonneg _ _ he0,
    mul_min_of_nonneg _ _ he0]
  exact le_min hc₀ (le_min ((Nat.cast_le.mpr hL₁).trans hc₁) ((Nat.cast_le.mpr hL₂).trans hc₂))

/-! ### Label words -/

/-- A word of `h ≥ 1` labels, each with a cost below `c`, sums to a label of cost below
`h c`. -/
theorem labelCost_word {l : Filter ℕ} {S : ℕ → AddSubmonoid ℕ} {e h : ℕ} {L : Finset (ZMod e)}
    {c : ℝ} (hh : 1 ≤ h) (hL : ∀ r ∈ L, ∃ κ < c, LabelCost l S e r κ) {ν : ZMod e}
    (hν : ν ∈ sumFinset (fun _ : Fin h => L)) : ∃ κ < h * c, LabelCost l S e ν κ := by
  obtain ⟨f, hf, rfl⟩ := (mem_sumFinset_iff _ _).mp hν
  choose κ hκ hcost using fun i => hL (f i) (hf i)
  refine ⟨∑ i, κ i, ?_, labelCost_sum hcost⟩
  calc ∑ i, κ i < ∑ _ : Fin h, c :=
        Finset.sum_lt_sum_of_nonempty ⟨⟨0, hh⟩, Finset.mem_univ _⟩ fun i _ => hκ i
    _ = h * c := by simp

/-- A label of cost below the cutoff `s` lies in the eventual top labels. -/
theorem mem_of_labelCost {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {x : ℕ → ℕ} {s κ : ℝ}
    {e : ℕ} {A : Finset (ZMod e)} {ν : ZMod e} (hcost : LabelCost U S e ν κ) (hκ : κ < s)
    (hA : ∀ᶠ n in U, e ∣ x n ∧ topLabels (S n) (x n) ⌊s * n⌋₊ e = A) : ν ∈ A := by
  obtain ⟨m, hm, hle⟩ := hcost
  obtain ⟨n, ⟨hmS, hmν⟩, hmle, hex, hAn⟩ := (hm.and ((hle (s - κ) (by linarith)).and hA)).exists
  have hmY : m n ≤ ⌊s * n⌋₊ := Nat.le_floor (by convert hmle using 2; ring)
  rw [← hAn, ← hmν]
  exact Finset.mem_image.mpr ⟨_, natCast_mem_rowResidues hmS hmY, ZMod.cast_natCast hex _⟩

/-- An order below `11` with `4 k = e + 1` divides `420`. -/
theorem eleven_le_of_card {e k : ℕ} (hk : 4 * k = e + 1) (hnd : ¬ e ∣ 420) : 11 ≤ e := by
  by_contra hlt
  interval_cases e <;> omega

/-! ### The early-top rows -/

/-- **Saturated top.** At an entry passing `topEntryOK` whose least scale is at most the
scale `a`, a profile above the entry's benchmark at its cutoff has a top window of at most
`a/4`. -/
theorem windowMass_le_quarter {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 0 < a)
    {t : TopEntry} (ht : topEntryOK t = true) (hla : (t.lo.val : ℝ) ≤ a)
    (hB : (t.bench.val : ℝ) < P t.cutoff.val) : windowMass P a t.cutoff.val ≤ a / 4 := by
  classical
  obtain ⟨cutoff, lo, B, ps⟩ := t
  simp only [topEntryOK, topSaturatedOK, Bool.and_eq_true] at ht
  obtain ⟨⟨⟨hbud, hchain⟩, horders⟩, hlarge⟩ := ht
  dsimp only at hla hB ⊢
  have hBnn : (0 : ℝ) ≤ B.val := by exact_mod_cast NQ.val_nonneg _
  have has : a < cutoff.val := by
    by_contra! hsa
    have := Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ hsa
    linarith
  have hbud' : 4 * (cutoff.val : ℝ) < 1 + lo.val := by
    have h := (NQ.lt_iff _ _).mp hbud
    rw [NQ.val_nsmul, NQ.val_add, NQ.val_ofNat] at h
    exact_mod_cast h
  set s : ℝ := (cutoff.val : ℝ) with hsdef
  have hs : 0 ≤ s := (ha.trans has).le
  by_contra! hW
  -- The top window of the least period has a limiting mass above `a/4`.
  let x (n : ℕ) := leastPositive (S n)
  have hx : IsActualPeriod U S x a := leastPositive_actualPeriod hP ha
  have hx₀ : ∀ᶠ n in U, 0 < x n := by
    filter_upwards [hx.tendsto.eventually (lt_mem_nhds ha)] with n hn
    exact Nat.pos_of_ne_zero fun h => by simp [h] at hn
  have hTs : Tendsto (fun n : ℕ => (⌊s * n⌋₊ : ℝ) / n) U (𝓝 s) :=
    ((tendsto_nat_floor_mul_div_atTop hs).comp tendsto_natCast_atTop_atTop).mono_left
      hP.le_atTop
  set R := fun n => rowResidues (S n) (x n) ⌊s * n⌋₊ with hRdef
  have hR : Tendsto (fun n => ((R n).card : ℝ) / n) U (𝓝 (windowMass P a s)) :=
    Shared.projectedPrefixLimit U S P x a hP.toIsProfile hx _ s hTs
  set W := windowMass P a s
  have hgap : 0 < 4 * W - a := by linarith
  set N := ⌈a / (4 * W - a)⌉₊ + 1 with hNdef
  have hN1 : 1 ≤ N := by omega
  have hNgap : a < N * (4 * W - a) := by
    have hc := Nat.le_ceil (a / (4 * W - a))
    rw [div_le_iff₀ hgap] at hc
    have : (N : ℝ) * (4 * W - a) = ⌈a / (4 * W - a)⌉₊ * (4 * W - a) + (4 * W - a) := by
      simp only [N]
      push_cast
      ring
    linarith
  have hlim₁ : Tendsto (fun n : ℕ => 4 * (((R n).card : ℝ) / n) - (x n : ℝ) / n) U
      (𝓝 (4 * W - a)) :=
    (hR.const_mul 4).sub hx.tendsto
  have hlim₂ : Tendsto (fun n : ℕ =>
      (N : ℝ) * (4 * (((R n).card : ℝ) / n) - (x n : ℝ) / n) - (x n : ℝ) / n) U
      (𝓝 (N * (4 * W - a) - a)) :=
    (hlim₁.const_mul _).sub hx.tendsto
  have hb : ∀ᶠ n in U, 4 * s - 1 < (x n : ℝ) / n :=
    hx.tendsto.eventually (lt_mem_nhds (by linarith))
  -- Eventually the fourfold top is saturated at an order at most `N`.
  have hsat : ∀ᶠ n in U, ∃ e ≤ N, TopSaturated (S n) n (x n) ⌊s * n⌋₊ N e := by
    filter_upwards [hlim₁.eventually (lt_mem_nhds hgap),
      hlim₂.eventually (lt_mem_nhds (show (0 : ℝ) < N * (4 * W - a) - a by linarith)),
      hP.le_atTop (eventually_gt_atTop 0), hx.mem,
      hx₀, hP.omits, h420, hb] with n h₁ h₂ hn₀ hxS hx0 hmiss hdiv hb'
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn₀
    have hn0 : (n : ℝ) ≠ 0 := hn'.ne'
    have e₁ : (4 * (((R n).card : ℝ) / n) - (x n : ℝ) / n) * n = 4 * (R n).card - x n := by
      field_simp
    have e₂ : ((N : ℝ) * (4 * (((R n).card : ℝ) / n) - (x n : ℝ) / n) - (x n : ℝ) / n) * n =
        N * (4 * (R n).card - x n) - x n := by
      rw [sub_mul, mul_assoc, e₁, div_mul_cancel₀ _ hn0]
    have hlt : x n < 4 * (R n).card := by
      have h := mul_pos h₁ hn'
      rw [e₁] at h
      exact_mod_cast (show ((x n : ℕ) : ℝ) < ((4 * (R n).card : ℕ) : ℝ) by push_cast; linarith)
    have hle : x n ≤ N * (4 * (R n).card - x n) := by
      have h := mul_pos h₂ hn'
      rw [e₂] at h
      have : ((x n : ℕ) : ℝ) ≤ ((N * (4 * (R n).card - x n) : ℕ) : ℝ) := by
        push_cast [Nat.cast_sub hlt.le]
        linarith
      exact_mod_cast this
    have hstrict := (lt_div_iff₀ hn').mp hb'
    have hfloor := Nat.floor_le (show 0 ≤ s * n by positivity)
    have hbudget : 4 * ⌊s * n⌋₊ + 1 ≤ n + x n := by
      have hlt : ((4 * ⌊s * n⌋₊ : ℕ) : ℝ) < n + x n := by
        push_cast
        nlinarith only [hstrict, hfloor]
      exact_mod_cast hlt
    exact fourfold_saturated hxS hx0 hmiss hdiv hbudget hlt hle
  -- Fix the order, the top labels and the target label.
  obtain ⟨e, -, hsatE⟩ := exists_eventually_of_bounded hsat
  obtain ⟨n₁, hn₁, hdiv₁⟩ := (hsatE.and h420).exists
  have he : 0 < e := hn₁.pos
  have he11 : 11 ≤ e := eleven_le_of_card hn₁.card fun h => hn₁.not_dvd (h.trans hdiv₁)
  have : NeZero e := ⟨he.ne'⟩
  obtain ⟨A, hA⟩ := exists_eventually_eq U fun n => topLabels (S n) (x n) ⌊s * n⌋₊ e
  obtain ⟨b, hb⟩ := eventually_targetLabel U e
  obtain ⟨n₀, hsat₀, hA₀, hb₀, hdiv₀⟩ := (hsatE.and (hA.and (hb.and h420))).exists
  have hA0 : 0 ∈ A := hA₀ ▸ hsat₀.zero_mem
  have hmiss : (n₀ : ZMod e) ∉ A + A + (A + A) := hA₀ ▸ hsat₀.miss
  have h4 : 4 * A.card = e + 1 := hA₀ ▸ hsat₀.card
  have h2 : 2 * (A + A).card + 1 = e := hA₀ ▸ hsat₀.card_add
  have hAev : ∀ᶠ n in U, e ∣ x n ∧ topLabels (S n) (x n) ⌊s * n⌋₊ e = A :=
    (hsatE.and hA).mono fun n h => ⟨h.1.dvd, h.2⟩
  -- Every label of `A + A` has a tail from `2 s - (2 - (N - 1)/(2 N)) a`.
  set ρ : ℝ := ((N - 1 : ℕ) : ℝ) / ((2 * N : ℕ) : ℝ) with hρdef
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ ≤ 1 / 2 := by
    rw [hρdef, div_le_iff₀ (by exact_mod_cast (show 0 < 2 * N by omega))]
    push_cast [Nat.cast_sub hN1]
    linarith
  have hC : 0 ≤ s + s - (2 - ρ) * a := by nlinarith
  have htail : ∀ α ∈ A, ∀ α' ∈ A, LabelTail U S e (α + α') (s + s - (2 - ρ) * a) := by
    intro α hα α' hα'
    refine labelTail_of_filled_windowHoles (p := N - 1) (q := 2 * N) hP.le_atTop
      (hx₀.and hx.mem) he (by omega) hx.tendsto hTs hTs ?_
    filter_upwards [hsatE, hA] with n hn hAn
    exact ⟨hn.dvd, hn.holes α (hAn ▸ hα) α' (hAn ▸ hα')⟩
  -- The label profile at the cutoff, and the labels of least scale below each piece's end.
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile (S := S) U hs e
  set Q := Finset.univ.filter fun r : ZMod e => 0 < μ r
  set L : TopPiece → Finset (ZMod e) := fun p => insert 0 (Q.filter fun r => lam r < p.hi.val)
  have hhi : ∀ p ∈ ps, (0 : ℝ) < p.hi.val := fun p hp =>
    (show (0 : ℝ) ≤ p.lo.val by exact_mod_cast NQ.val_nonneg _).trans_lt (topChain_lt hchain p hp)
  have hcostL : ∀ p ∈ ps, ∀ r ∈ L p, ∃ κ < (p.hi.val : ℝ), LabelCost U S e r κ := by
    intro p hp r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact ⟨0, hhi p hp, labelCost_zero e⟩
    · obtain ⟨hrQ, hlam⟩ := Finset.mem_filter.mp hr
      exact ⟨lam r, hlam, labelCost_of_leastScale hP.le_atTop hL (Finset.mem_filter.mp hrQ).2⟩
  -- Each piece's labels obey the checked caps.
  set ds := topDivisors e (Nat.gcd n₀ e)
  have hcards : ∀ p ∈ ps, (e < 200 → (L p).card ≤ topRate e ds p) ∧
      (200 ≤ e → ((L p).card : ℝ) ≤ e * (topLargeRate p).val) := by
    intro p hp
    obtain ⟨hlong, hshort, hhs, hjs⟩ := topChain_piece hchain p hp
    have hpj : (p.hi.val : ℝ) ≤ s := by
      have : (1 : ℝ) ≤ p.short := by exact_mod_cast hshort
      nlinarith [hhi p hp]
    refine card_le_topRate hdiv₀ hA0 hmiss h4 h2 (Finset.mem_insert_self _ _) ?_ hlong hshort
      ?_ ?_
    · intro r hr
      obtain ⟨κ, hκ, hcost⟩ := hcostL p hp r hr
      exact mem_of_labelCost hcost (hκ.trans_le hpj) hAev
    · intro ν hν
      obtain ⟨κ, hκ, hcost⟩ := labelCost_word hshort (hcostL p hp) hν
      exact mem_of_labelCost hcost (hκ.trans_le hjs) hAev
    · intro ν hν hD
      obtain ⟨κ, hκ, hcost⟩ := labelCost_word hlong (hcostL p hp) hν
      obtain ⟨α, hα, α', hα', hsum⟩ := Finset.mem_add.mp hD
      have hT := labelTail_add_labelCost hC (htail α hα α' hα') hcost
      rw [hsum, sub_add_cancel, hb₀] at hT
      have h1 := one_le_of_labelTail_target hP hb hT
      have hρa : ρ * a ≤ a / 2 := by nlinarith
      linarith
  -- The rate of each piece and its integral.
  let f : TopPiece → NQ := if e < 200 then fun p => ⟨topRate e ds p, e - 1⟩ else topLargeRate
  have hrate : ∀ p ∈ ps, ((L p).card : ℝ) ≤ e * (f p).val := by
    intro p hp
    by_cases h200 : e < 200
    · simp only [f, h200, ite_true]
      have hval : (((⟨topRate e ds p, e - 1⟩ : NQ).val : ℚ) : ℝ) = (topRate e ds p : ℝ) / e := by
        simp only [NQ.val, NQ.den, Nat.succ_eq_add_one, Nat.sub_add_cancel he]
        push_cast
        ring
      rw [hval, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr he.ne')]
      exact_mod_cast (hcards p hp).1 h200
    · simp only [f, h200, ite_false]
      exact (hcards p hp).2 (by omega)
  have hfB : ((topIntegral f ps).val : ℝ) ≤ B.val := by
    by_cases h200 : e < 200
    · simp only [f, h200, ite_true]
      have ho := List.all_eq_true.mp horders e (List.mem_range.mpr h200)
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Nat.blt_eq] at ho
      rcases ho with (ho | ho) | ho
      · omega
      · omega
      have hgcd : Nat.gcd e 420 ∣ Nat.gcd n₀ e :=
        Nat.dvd_gcd ((Nat.gcd_dvd_right e 420).trans hdiv₀) (Nat.gcd_dvd_left e 420)
      have hb'e : Nat.gcd n₀ e < e := lt_of_le_of_ne (Nat.le_of_dvd he (Nat.gcd_dvd_right _ _))
        fun h => hsat₀.not_dvd (h ▸ Nat.gcd_dvd_left n₀ e)
      have hb := List.all_eq_true.mp ho (Nat.gcd n₀ e) (List.mem_range.mpr hb'e)
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hb
      rcases hb with ((hb | hb) | hb) | hb
      · exact absurd hb (Nat.gcd_pos_of_pos_right _ he).ne'
      · exact absurd (Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right n₀ e)) hb
      · exact absurd (Nat.mod_eq_zero_of_dvd hgcd) hb
      · exact cast_le hb
    · simp only [f, h200, ite_false]
      exact cast_le hlarge
  -- The label masses: `e P(s) ≤ ∑ (s - λ) ≤ ∑ (hi - lo) |L| ≤ e B`.
  have hmass : (e : ℝ) * P s ≤ e * B.val := by
    rw [← sum_labelMass hP.toIsProfile hL,
      ← Finset.sum_filter_of_ne fun r _ h => lt_of_le_of_ne (labelMass_nonneg hL r) (Ne.symm h)]
    have hpack (r : ZMod e) (hr : r ∈ Q) := labelPacking he hP hs hL (Finset.mem_filter.mp hr).2
    calc ∑ r ∈ Q, μ r ≤ ∑ r ∈ Q, (s - lam r) :=
          Finset.sum_le_sum fun r hr => by linarith [(hpack r hr).1]
      _ ≤ (ps.map fun p => ((p.hi.val : ℝ) - p.lo.val) *
            (Q.filter fun r => lam r < p.hi.val).card).sum :=
          sum_sub_le_pieces hchain Q lam fun r hr => by linarith [(hpack r hr).2]
      _ ≤ (ps.map fun p => ((p.hi.val : ℝ) - p.lo.val) * (e * (f p).val)).sum := by
          apply List.sum_le_sum
          intro p hp
          refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr (topChain_lt hchain p hp).le)
          refine le_trans ?_ (hrate p hp)
          exact_mod_cast Finset.card_le_card (Finset.subset_insert _ _)
      _ = e * (ps.map fun p => ((p.hi.val : ℝ) - p.lo.val) * (f p).val).sum := by
          rw [← List.sum_map_mul_left]
          congr 1
          exact List.map_congr_left fun p _ => by ring
      _ = e * (topIntegral f ps).val := by rw [topIntegral_val f (topChain_lt hchain)]
      _ ≤ e * B.val := mul_le_mul_of_nonneg_left hfB (Nat.cast_nonneg e)
  have he' : (0 : ℝ) < e := Nat.cast_pos.mpr he
  have := le_of_mul_le_mul_left hmass he'
  linarith

/-- An early-top row that passes `earlyTopRowOK` holds for a profile above the run's benchmark
at the cutoff. -/
theorem earlyTopRow_holds {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) {cutoff B lo hi : NQ}
    (hB : (B.val : ℝ) < P cutoff.val) (hlo : (0 : ℝ) < lo.val) (hla : (lo.val : ℝ) ≤ a)
    (hah : a ≤ hi.val) {size : ℕ} {b : BaseRow}
    (h : earlyTopRowOK earlyTopEntries cutoff B lo hi size b = true) :
    b.row.Holds size (generatorWindows P a cutoff.val) := by
  have ha : 0 < a := hlo.trans_le hla
  simp only [earlyTopRowOK, Bool.and_eq_true, Nat.blt_eq, List.any_eq_true] at h
  obtain ⟨⟨⟨hsize, hd⟩, hrhs⟩, t, ht, hent⟩ := h
  obtain ⟨⟨⟨⟨hc₁, hc₂⟩, hl₁⟩, hl₂⟩, hbench⟩ := hent
  have hcut : (t.cutoff.val : ℝ) = cutoff.val := le_antisymm (cast_le hc₁) (cast_le hc₂)
  have hlo' : (t.lo.val : ℝ) = lo.val := le_antisymm (cast_le hl₁) (cast_le hl₂)
  have hq := windowMass_le_quarter hP h420 ha (List.all_eq_true.mp earlyTopEntries_ok t ht)
    (by rw [hlo']; exact hla) (by rw [hcut]; exact (cast_le hbench).trans_lt hB)
  rw [hcut] at hq
  unfold Row.Holds
  rw [sum_unitDiff hd, Finset.sum_sub_distrib]
  simp only [reduceCtorEq, ite_false, Finset.sum_const_zero, sub_zero, Finset.sum_ite_eq',
    Finset.mem_range, hsize, ite_true, generatorWindows, Nat.cast_zero, zero_mul]
  have hr := cast_le hrhs
  rw [NQ.val_divNat] at hr
  push_cast at hr
  linarith

/-- The early-top rows of every ledger run hold. -/
theorem ledgerFamilyRows_earlyTop : LedgerFamilyRows .earlyTop := by
  intro r hr U S P a hP hS hB c hc hclo hchi b hb hfam
  have hcell := List.all_eq_true.mp (List.all_eq_true.mp ledgerRuns_earlyTopOK r hr) c hc
  have hrow := List.all_eq_true.mp hcell b hb
  simp only [hfam, decide_true, Bool.not_true, Bool.false_or] at hrow
  have hel := List.all_eq_true.mp (List.all_eq_true.mp ledgerRuns_elementaryOK r hr) c hc
  simp only [Bool.and_eq_true] at hel
  have hpos : (0 : ℝ) < c.lo.val := by
    have h := (NQ.lt_iff _ _).mp hel.1
    rw [NQ.val_ofNat] at h
    exact_mod_cast h
  exact earlyTopRow_holds hP (hS.mono fun n h => h.1) hB hpos hclo hchi hrow

end Erdos361.Row19
