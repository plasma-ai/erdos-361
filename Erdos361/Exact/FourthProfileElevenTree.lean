module

public import Erdos361.Exact.FourthProfileElevenRunsData
public import Erdos361.UpperBound.Rows.Row19.Donors
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row19.Block
import Erdos361.UpperBound.Rows.Row19.EarlyTop
import Erdos361.UpperBound.Rows.Row19.Prefix
import Erdos361.UpperBound.Rows.Row19.Pure
import Erdos361.UpperBound.Rows.Row19.SplitWords
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Scaled
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Ledger rows on the order-eleven ramp

Changing a run's benchmark leaves the cells and their split rows
unchanged. Recheck the leaf payments at the lower benchmark and
supply the top and block rows at the actual profile.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Certificates Certificates.T4Generator Row19 Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- Every original run gives its non-strict estimate. -/
theorem fourth_eleven_ledger (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (r : Run) (hr : r ∈ ledgerRuns) (ha : (r.low.val : ℝ) ≤ a) (hb : a ≤ r.high.val) :
    P r.cutoff.val ≤ r.benchmark.val := by
  have hrows : LedgerRows := by
    refine ledgerRows_of_families (fun f hf => ?_)
      (fun _ hm => branchRows_of_receiverLeaves hm (receiverLeaves hm))
    simp only [physicalFamilies, List.mem_cons, List.mem_nil_iff, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ledgerFamilyRows_block
    · exact ledgerFamilyRows_pure
    · exact ledgerFamilyRows_prefixCap
    · exact ledgerFamilyRows_earlyTop
  exact (ledgerRun_scaled hrows hr).profile_le hP hS ha hb

/-- The split and donor hypotheses at a reduced benchmark. -/
private theorem fourth_eleven_covered (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    {r : Run} (hr : r ∈ ledgerRuns) {c : Cell} (hc : c ∈ r.cells)
    (hlo : (0 : ℝ) < c.lo.val) (hclo : (c.lo.val : ℝ) ≤ a) (hchi : a ≤ c.hi.val)
    (hcell : cellOK r.cutoff (reducedRun r).benchmark c = true)
    (hdon : ∃ dss, runDonorsOK (reducedRun r) dss = true) :
    c.tree.Covered c.size (generatorWindows P a r.cutoff.val)
      (reducedRun r).benchmark.val c.rows := by
  obtain ⟨dss, hdss⟩ := hdon
  obtain ⟨ds, hds⟩ := cellsDonorsOK_sound r.cells dss hdss c hc
  have h420 := hS.mono fun _ hn => hn.1
  have hz (q : ℕ) : 0 ≤ generatorWindows P a r.cutoff.val q :=
    sub_nonneg.mpr (profile_monotone hP.toIsProfile (sub_le_self _ (hlo.le.trans hclo)))
  have hreach : (r.cutoff.val : ℝ) ≤ (c.size + 1) * c.lo.val := by
    have := cutoff_le_size hcell
    push_cast at this
    exact this
  have hlohi : (c.lo.val : ℝ) ≤ c.hi.val := hclo.trans hchi
  have hsplits := List.all_eq_true.mp (List.all_eq_true.mp ledgerRuns_splitsOK r hr) c hc
  refine Tree.covered_of_splits (fun word rhs options hok => ?_) c.rows c.tree hsplits
    (Tree.receivers_of_donorsOK hz
      (fun m p hp => donorFacts hP h420 hclo hchi m p hp) c.rows c.tree ds hds)
  rcases Bool.or_eq_true_iff.mp hok with hp | ht
  · obtain ⟨i, j, g, h, k, J, trim, hf, t, ht, hth, htk, htJ, hcov⟩ := pairSplitOK_sound hlohi hp
    exact pairSplit_holds hP h420 hlo hclo hchi hreach hf (List.all_eq_true.mp pairTables_ok t ht)
      hth htk htJ hcov
  · obtain ⟨t, htt, hf, hcov⟩ := tripleSplitOK_sound hlohi ht
    exact tripleSplit_holds hP h420 hlo hclo hchi hreach hf
      (List.all_eq_true.mp tripleTables_ok t htt) hcov

/-- The top and block rows, together with the rows that do not
depend on the benchmark, pay for the entire reduced tree. -/
theorem fourth_eleven_tree (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    {r : Run} (hr : r ∈ ledgerRuns) (ha : (r.low.val : ℝ) ≤ a) (hb : a ≤ r.high.val)
    (hok : runOK (reducedRun r) = true)
    (hdon : ∃ dss, runDonorsOK (reducedRun r) dss = true)
    (htop : ∀ {c : Cell}, c ∈ r.cells → (c.lo.val : ℝ) ≤ a → a ≤ c.hi.val →
      ∀ {b : BaseRow}, b ∈ c.base → b.family = .block ∨ b.family = .earlyTop →
        b.row.Holds c.size (generatorWindows P a r.cutoff.val)) :
    P r.cutoff.val ≤ (reducedRun r).benchmark.val := by
  simp only [runOK, Bool.and_eq_true] at hok
  obtain ⟨c, hc, hclo, hchi⟩ := chainOK_sound hb r.cells r.low ha
    (by exact_mod_cast (NQ.lt_iff _ _).mp hok.2) hok.1.2
  have hcell : cellOK r.cutoff (reducedRun r).benchmark c = true :=
    List.all_eq_true.mp hok.1.1 c hc
  have hel := List.all_eq_true.mp (List.all_eq_true.mp ledgerRuns_elementaryOK r hr) c hc
  simp only [Bool.and_eq_true] at hel
  have hlo : (0 : ℝ) < c.lo.val := by
    have h := (NQ.lt_iff _ _).mp hel.1
    rw [NQ.val_ofNat] at h
    exact_mod_cast h
  have hbase (b : BaseRow) (hmem : b ∈ c.base) :
      b.row.Holds c.size (generatorWindows P a r.cutoff.val) := by
    have hrow := List.all_eq_true.mp hel.2 b hmem
    suffices h : b.family ∈ physicalFamilies ∨
        b.row.Holds c.size (generatorWindows P a r.cutoff.val) by
      rcases h with hf | h
      · simp only [physicalFamilies, List.mem_cons, List.mem_nil_iff, or_false] at hf
        rcases hf with hf | hf | hf | hf
        · exact htop hc hclo hchi hmem (.inl hf)
        · have hp := List.all_eq_true.mp (List.all_eq_true.mp ledgerRuns_pureOK r hr) c hc
          have hp' := List.all_eq_true.mp hp b hmem
          simp only [hf, decide_true, Bool.not_true, Bool.false_or] at hp'
          exact pureRow_holds hP (hS.mono fun _ h => h.1) hlo hclo hchi hp'
        · have hp := List.all_eq_true.mp (List.all_eq_true.mp ledgerRuns_prefixOK r hr) c hc
          have hp' := List.all_eq_true.mp hp b hmem
          simp only [hf, decide_true, Bool.not_true, Bool.false_or] at hp'
          exact prefixRow_holds hP (hS.mono fun _ h => h.1) hlo hclo hchi hp'
        · exact htop hc hclo hchi hmem (.inr hf)
      · exact h
    cases hfam : b.family <;> simp only [baseRowOK, hfam] at hrow <;>
      first
      | exact Or.inr (slotRow_holds hP hlo hclo hrow)
      | exact Or.inr (orderRow_holds hP (hlo.trans_le hclo) hrow)
      | exact absurd hrow (by decide)
      | exact Or.inl (of_decide_eq_true hrow)
  have hcov := fourth_eleven_covered hP hS hr hc hlo hclo hchi hcell hdon
  have hz (q : ℕ) : 0 ≤ generatorWindows P a r.cutoff.val q :=
    sub_nonneg.mpr (profile_monotone hP.toIsProfile (sub_le_self _ (hlo.le.trans hclo)))
  have hsum := cell_sound hcell hz hbase hcov
  have hreach := cutoff_le_size hcell
  have hbottom : (r.cutoff.val : ℝ) - (c.size : ℝ) * a ≤ a := by
    have hscale := mul_le_mul_of_nonneg_left hclo (show (0 : ℝ) ≤ (c.size + 1 : ℕ) by positivity)
    push_cast at hreach hscale
    linarith
  have htel := windowTelescoping hP _ c.size hbottom
  exact htel.trans_le hsum

end Erdos361.Reciprocal
