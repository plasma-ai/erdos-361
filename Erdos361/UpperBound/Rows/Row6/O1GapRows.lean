module

public import Erdos361.Certificates.Row6O1.Sound
public import Erdos361.UpperBound.Rows.Row6.O1Gap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The forbidden-interval rows of O1

The O1 tables use seven choices of family, arity, reflection and pullback. Their gates put the
two row endpoints in the corresponding forbidden interval, so the row has zero cost. -/

@[expose] public section

namespace Erdos361.Row6

open Certificates Certificates.Row6O1

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The parameters of the gap rows used by the O1 certificates. -/
def o1GapTypes : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(2, 4, 0, 0, 1, 0), (2, 4, 0, 0, 1, 1), (2, 4, 0, 0, 2, 0), (2, 5, 0, 0, 1, 0),
    (3, 5, 0, 0, 1, 0), (4, 4, 1, 1, 1, 0), (4, 4, 2, 0, 1, 0)]

/-- A gap row at two ordered endpoints of a forbidden interval. -/
private theorem o1_gap_holds (hP : StandingProfile U S P a) (prm : ℕ × ℕ × ℕ) {u v : Pt}
    {kind K j p m i : ℕ} (huv : u.real a ≤ v.real a)
    (hF : ForbiddenInterval U S (u.real a) (v.real a)) :
    (Row.gap u v kind K j p m i).Holds P a prm := by
  have h := profile_le_of_forbidden hP.toIsProfile huv hF
  simp [Row.Holds, Row.terms, Row.cost, termsReal, costReal, SQ.val_ofNat]
  linarith

/-- Family 2 with any positive pullback multiplier and the three affine lower gates. -/
private theorem o1_gap_family2 (hP : StandingProfile U S P a) (ha : 0 < a)
    (hcap : WindowPairCap P a) (hexcess : 3 / 28 < P (37 / 84)) (prm : ℕ × ℕ × ℕ)
    {u v : Pt} {K m i : ℕ} (hK : 1 ≤ K) (hm : 1 ≤ m) (huv : u.real a ≤ v.real a)
    (h₀ : (1 - 2 * (37 / 84) - 2 * (3 / 28 - K * a / 4) - i * a) / m ≤ u.real a)
    (h₁ : (1 - 2 * ((1 + (2 * K - 1) * a) / 4) - 2 * (3 / 28 - K * a / 4) - i * a) / m ≤ u.real a)
    (h₂ : (1 - 2 * ((K + 1) * a) - 2 * (3 / 28 - K * a / 4) - i * a) / m ≤ u.real a)
    (h₃ : v.real a ≤ (1 - 2 * (37 / 84) + 2 * (3 / 28 - K * a / 4) - i * a) / m) :
    (Row.gap u v 2 K 0 0 m i).Holds P a prm := by
  have hF := o1_forbidden_family2 hP ha hcap hexcess hK
  have hx := leastPositive_actualPeriod hP ha
  dsimp only at hF
  have hpull := ForbiddenInterval.pullback hP.le_atTop hx.mem hx.tendsto hF hm i
  refine o1_gap_holds hP prm huv (hpull.mono ?_ h₃)
  rcases min_choice (37 / 84 : ℝ) (min ((1 + (2 * K - 1) * a) / 4) ((K + 1) * a)) with h | h
  · rwa [h]
  · rw [h]
    rcases min_choice ((1 + (2 * (K : ℝ) - 1) * a) / 4) ((K + 1) * a) with h' | h'
    · rwa [h']
    · rwa [h']

/-- The physical gap rules for the parameter choices in the checked O1 tables. -/
theorem o1_gap (hP : StandingProfile U S P a) (ha : 0 < a) (ha' : a < 1)
    (hcaps : Row6Mid.ShortCaps U S P) (hexcess : 3 / 28 < P (37 / 84)) (prm : ℕ × ℕ × ℕ)
    {u v : Pt} {kind K j p m i : ℕ} (hkind : (kind, K, j, p, m, i) ∈ o1GapTypes)
    (hg : ∀ g ∈ (Row.gap u v kind K j p m i).gates, 0 ≤ g.real a) :
    (Row.gap u v kind K j p m i).Holds P a prm := by
  have hx := leastPositive_actualPeriod hP ha
  simp only [o1GapTypes, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hkind
  rcases hkind with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  all_goals
    norm_num [Row.gates, gapPieces, SQ.val_ofNat, SQ.val_add, SQ.val_sub, SQ.val_mul,
      Cert8A.val_frac] at hg
  all_goals first
    | (refine o1_gap_family2 hP ha (hcaps _ _ hx ha') hexcess prm (by norm_num) (by norm_num)
        (by linarith [hg.1]) (by norm_num; linarith only [hg.2.1])
        (by norm_num; linarith only [hg.2.2.1]) (by norm_num; linarith only [hg.2.2.2.1])
        (by norm_num; linarith only [hg.2.2.2.2.1]))
    | (refine o1_gap_holds hP prm (kind := 3) (by linarith [hg.1])
        ((o1_forbidden_family3s hP ha hcaps hexcess).mono ?_ ?_)
       · exact max_le (by linarith [hg.2.1]) (max_le (by linarith [hg.2.2.1]) (by linarith [hg.2.2.2.1]))
       · linarith [hg.2.2.2.2])
    | (refine o1_gap_holds hP prm (kind := 4) (j := 1) (by linarith [hg.1])
        ((o1_forbidden_family3t hP ha hcaps hexcess 1 1).mono ?_ ?_)
       · exact max_le (by linarith [hg.2.1]) (max_le (by linarith [hg.2.2.1])
           (by norm_num; linarith only [hg.2.2.2.1]))
       · exact le_min (by linarith [hg.2.2.2.2.1]) (by norm_num; linarith only [hg.2.2.2.2.2]))
    | (refine o1_gap_holds hP prm (kind := 4) (j := 2) (by linarith [hg.1])
        ((o1_forbidden_family3t hP ha hcaps hexcess 2 0).mono ?_ ?_)
       · exact max_le (by linarith [hg.2.1]) (max_le (by linarith [hg.2.2.1])
           (by norm_num; linarith only [hg.2.2.2.1]))
       · exact le_min (by linarith [hg.2.2.2.2.1]) (by norm_num; linarith only [hg.2.2.2.2.2]))

end Erdos361.Row6
