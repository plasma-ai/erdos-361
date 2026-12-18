module

public import Erdos361.Certificates.BandsScalar.Rank

/-! # Physical scalar quotient ranks bounded by the recorded arity profile -/

@[expose] public section

namespace Erdos361.Certificates.BandsScalar

private theorem rank_lookup {p : Profile} {m h j d i : ℕ} {v : Cap} {cs : List Change}
    (hk : 2 ≤ p.index) (hi : p.index ≤ i) (hd : p.index + 2 ≤ d) (hm : ¬ d ∣ m)
    (hj : 0 < j) (hr : h * (j-1) + 2 ≤ d) (hc : changesOK i v cs = true)
    (hok : rankChangesOK m p.index v cs = true)
    (hs : d < 2*p.index-2 → (j : ℝ)/d ≤ real v.1)
    (hl : 2*p.index-2 ≤ d → (j : ℝ)/d ≤ real v.2) :
    (d < 2*p.index-2 → (j : ℝ)/d ≤ real (lookup v cs h).1) ∧
      (2*p.index-2 ≤ d → (j : ℝ)/d ≤ real (lookup v cs h).2) := by
  induction cs generalizing i v with
  | nil => exact ⟨hs, hl⟩
  | cons x xs ih =>
    rcases x with ⟨a,u⟩
    simp only [changesOK, Bool.and_eq_true, Nat.blt_eq] at hc
    simp only [rankChangesOK, Bool.and_eq_true, Bool.or_eq_true] at hok
    simp only [lookup, Nat.blt_eq]
    split <;> rename_i ha
    · exact ⟨hs,hl⟩
    · apply ih (by omega) hc.2 hok.2
      · intro hd'
        rcases hok.1.1 with heq | hpass
        · exact (hs hd').trans_eq (same_real heq)
        · exact smallOK_sound hpass (by omega) (by omega) hd hd' hm hj hr
      · intro hd'
        rcases hok.1.2 with heq | hpass
        · exact (hl hd').trans_eq (same_real heq)
        · exact largeOK_sound hpass (by omega) (by omega) hd' hm hj hr

/-- Every projected own-row rank is bounded at its actual arity, for all missing indices
in the fully divisible case. The band index is the lower bound on the arity. -/
theorem ranksOK_sound {p : Profile} {m h j d n : ℕ} (hp : profileOK p = true)
    (hok : ranksOK m p = true) (hk : 2 ≤ p.index) (hh : p.index ≤ h)
    (hdiv : ∀ q, 0 < q → q ≤ p.index+1 → q ∣ n) (hm : ¬ d ∣ n) (hd : 0 < d)
    (hj : 0 < j) (hr : h * (j-1) + 2 ≤ d) :
    (d < 2*p.index-2 → (j : ℝ)/d ≤ profileSmall p h) ∧
      (2*p.index-2 ≤ d → (j : ℝ)/d ≤ profileLarge p h) := by
  simp only [ranksOK, Bool.and_eq_true, Nat.beq_eq] at hok
  have hmiss : ¬ d ∣ m := by
    rw [hok.1.1.1]
    exact fun h => hm (h.trans (rankMod_dvd hdiv))
  have hd' : p.index+2 ≤ d := by
    by_contra! he
    exact hm (hdiv d hd (by omega))
  simp only [profileOK, Bool.and_eq_true] at hp
  have hb := rank_lookup (p := p) hk le_rfl hd' hmiss hj hr hp.2 hok.2
    (fun hu => smallOK_sound hok.1.1.2 le_rfl hh hd' hu hmiss hj hr)
    (fun hl => largeOK_sound hok.1.2 hk hh hl hmiss hj hr)
  simpa only [profileSmall, profileLarge, Profile.atArity, Nat.blt_eq,
    ite_eq_right (Nat.not_lt.mpr hh)] using hb

end Erdos361.Certificates.BandsScalar
