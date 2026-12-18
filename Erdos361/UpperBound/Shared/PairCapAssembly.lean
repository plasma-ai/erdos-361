module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Shared.PairCap
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Receiver
import Erdos361.UpperBound.Shared.Window
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The pair cap from its certificates

`CertificateA` and `CertificateB` use rational variables. Rounding the real label masses down
preserves the rows of `CertificateA`. Rounding the least-element scales up on a grid preserves
their order and the rank inequalities of `CertificateB`. The rounding error can be arbitrarily
small.

For bounded indices a unit of `ZMod e` normalizes the target label for `CertificateA`. At larger
indices the rank bound gives `CertificateB` its hypotheses. In either case an excess contradicts
the certificate. The Lipschitz bound on window mass then extends the pair cap to all nonnegative
cutoffs. -/

@[expose] public section

open Filter Topology

namespace Erdos361.Shared

/-- **`CertificateA` for real masses.** Rounding the masses down to rationals keeps every row,
so the bound of `CertificateA` holds for real masses. -/
theorem certificateA_real (hA : CertificateA) (e : ℕ) (he : e ∈ ({9, 11, 13} : Finset ℕ))
    (C Q : Finset (ZMod e)) (μ : ZMod e → ℝ) (h0C : (0 : ZMod e) ∈ C) (hC : 2 * C.card + 1 = e)
    (hCb : Disjoint C (C.image (fun c => (if e = 9 then 3 else ((e - 1 : ℕ) : ZMod e)) - c)))
    (hQb : Disjoint Q (C.image (fun c => (if e = 9 then 3 else ((e - 1 : ℕ) : ZMod e)) - c)))
    (hQ0 : (0 : ZMod e) ∉ Q) (hμ : ∀ r, 0 ≤ μ r) (hP : ∀ r ∈ insert 0 Q, μ r ≤ 11 / 26 - 1 / 24)
    (hii : ∀ (k : ℕ) (w : Fin k → ZMod e), 1 ≤ k → k ≤ 8 → (∀ i, w i ∈ Q) →
      (if e = 9 then 3 else ((e - 1 : ℕ) : ZMod e)) - ∑ i, w i ∈ C →
      ∑ i, μ (w i) ≤ k * (11 / 26) - 1 + 11 / 24)
    (hiii : ∀ (k : ℕ) (w : Fin k → ZMod e), 1 ≤ k → k ≤ 8 → (∀ i, w i ∈ Q) →
      ∑ i, w i = (if e = 9 then 3 else ((e - 1 : ℕ) : ZMod e)) →
      μ 0 + ∑ i, μ (w i) ≤ 11 / 26 + max 0 ((k : ℝ) * (11 / 26) - 1) + max 0 (11 / 24 - 11 / 26))
    (hiv : ∀ (k : ℕ) (w : Fin k → ZMod e), 2 ≤ k → k ≤ 8 → (∀ i, w i ∈ Q) →
      ∑ i, w i = (if e = 9 then 3 else ((e - 1 : ℕ) : ZMod e)) → (∃ i, w i ∈ C) →
      ∑ i, μ (w i) ≤ k * (11 / 26) - 1 + max 0 (11 / 24 - 11 / 26) +
        max 0 (1 - ((k : ℝ) - 1) * (11 / 26) - 1 / 24)) :
    (μ 0 + ∑ r ∈ Q, μ r) / e ≤ 37 / 364 := by
  have he1 : (1 : ℝ) ≤ e := by
    have : 1 ≤ e := by simp only [Finset.mem_insert, Finset.mem_singleton] at he; omega
    exact_mod_cast this
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  -- Round every mass down by less than `ε'`.
  set ε' := ε / (2 * (Q.card + 1)) with hε'
  have hε'0 : 0 < ε' := by positivity
  have hround (r : ZMod e) : ∃ q : ℚ, 0 ≤ q ∧ (q : ℝ) ≤ μ r ∧ μ r < q + ε' := by
    obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn (show μ r - ε' < μ r by linarith)
    refine ⟨max q 0, le_max_right _ _, ?_, ?_⟩
    · rw [Rat.cast_max, Rat.cast_zero]
      exact max_le h₂.le (hμ r)
    · rw [Rat.cast_max]
      linarith [le_max_left (q : ℝ) ((0 : ℚ) : ℝ)]
  choose q hq0 hqle hqlt using hround
  have hsum {k : ℕ} (w : Fin k → ZMod e) : ∑ i, (q (w i) : ℝ) ≤ ∑ i, μ (w i) :=
    Finset.sum_le_sum fun i _ => hqle (w i)
  have hcert := hA e he C Q q h0C hC hCb hQb hQ0 hq0
    (fun r hr => (Rat.cast_le (K := ℝ)).mp (by push_cast; exact (hqle r).trans (hP r hr)))
    (fun k w hk hk8 hw hwC => (Rat.cast_le (K := ℝ)).mp (by
      push_cast
      exact (hsum w).trans (hii k w hk hk8 hw hwC)))
    (fun k w hk hk8 hw hwb => (Rat.cast_le (K := ℝ)).mp (by
      push_cast
      exact (add_le_add (hqle 0) (hsum w)).trans (hiii k w hk hk8 hw hwb)))
    (fun k w hk hk8 hw hwb hwC => (Rat.cast_le (K := ℝ)).mp (by
      push_cast
      exact (hsum w).trans (hiv k w hk hk8 hw hwb hwC)))
  have hcertR : ((q 0 : ℝ) + ∑ r ∈ Q, (q r : ℝ)) / e ≤ 37 / 364 := by
    have := (Rat.cast_le (K := ℝ)).mpr hcert
    push_cast at this
    exact this
  -- The rounding costs at most `(|Q| + 1) ε' = ε / 2`.
  have herr : μ 0 + ∑ r ∈ Q, μ r ≤ (q 0 : ℝ) + ∑ r ∈ Q, (q r : ℝ) + (Q.card + 1) * ε' := by
    have h₁ : ∑ r ∈ Q, μ r ≤ ∑ r ∈ Q, ((q r : ℝ) + ε') :=
      Finset.sum_le_sum fun r _ => (hqlt r).le
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h₁
    linarith [hqlt 0]
  have hhalf : (Q.card + 1) * ε' = ε / 2 := by
    rw [hε']
    field_simp
  have he0 : (0 : ℝ) < e := by linarith
  calc (μ 0 + ∑ r ∈ Q, μ r) / e
      ≤ ((q 0 : ℝ) + ∑ r ∈ Q, (q r : ℝ) + ε / 2) / e :=
        div_le_div_of_nonneg_right (by linarith) he0.le
    _ = ((q 0 : ℝ) + ∑ r ∈ Q, (q r : ℝ)) / e + ε / 2 / e := add_div _ _ _
    _ ≤ 37 / 364 + ε / 2 := by
        refine add_le_add hcertR ?_
        rw [div_le_iff₀ he0]
        nlinarith
    _ < 37 / 364 + ε := by linarith

/-- **`CertificateB` for real scales.** Rounding the least-element scales up to the grid `ℤ / M`
keeps their order, their lower bound and the rank claim, so the bound of `CertificateB` holds
for real scales. -/
theorem certificateB_real (hB : CertificateB) (e : ℕ) (he : Odd e) (h17 : 17 ≤ e)
    (hex : e ∉ ({21, 35, 105} : Finset ℕ)) (ν : ℕ) (lam : ℕ → ℝ) (h2ν : 2 * ν + 1 ≤ e)
    (hlow : ∀ j, 1 ≤ j → j ≤ ν → 1 / 24 ≤ lam j)
    (hmono : ∀ j j', 1 ≤ j → j ≤ j' → j' ≤ ν → lam j ≤ lam j')
    (hclaim : ∀ (k : ℕ) (js : Fin k → ℕ), (∀ i, 1 ≤ js i ∧ js i ≤ ν) →
      (∀ d : ℕ, 1 < d → d ∣ e → ¬ d ∣ 105 →
        (if d = e then (e + 1) / 2 else (d - 1) / 2) ≤ ∑ i, js i * d / e) →
      13 / 24 ≤ ∑ i, lam (js i)) :
    (11 / 26 - 1 / 24 + ∑ j ∈ Finset.Icc 1 ν, (11 / 26 - lam j)) / e ≤ 37 / 364 := by
  have he0 : (0 : ℝ) < e := by
    have : 0 < e := by omega
    exact_mod_cast this
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨M, hM⟩ := exists_nat_gt ((ν + 1) / ε)
  have hM0 : (0 : ℝ) < M := lt_of_le_of_lt (by positivity) hM
  -- Round every scale up to the grid `ℤ / M`.
  set lamQ : ℕ → ℚ := fun j => (⌈lam j * M⌉ : ℚ) / M with hlamQ
  have hcast (j : ℕ) : (lamQ j : ℝ) = (⌈lam j * M⌉ : ℝ) / M := by
    rw [hlamQ]
    push_cast
    rfl
  have hup (j : ℕ) : lam j ≤ lamQ j := by
    rw [hcast, le_div_iff₀ hM0]
    exact Int.le_ceil _
  have hclose (j : ℕ) : (lamQ j : ℝ) < lam j + 1 / M := by
    rw [hcast, div_lt_iff₀ hM0, add_mul, one_div_mul_cancel hM0.ne']
    exact Int.ceil_lt_add_one _
  have hcert := hB e he h17 hex ν lamQ h2ν
    (fun j h1 h2 => (Rat.cast_le (K := ℝ)).mp (by push_cast; exact (hlow j h1 h2).trans (hup j)))
    (fun j j' h1 h2 h3 => by
      have h := Int.ceil_mono (mul_le_mul_of_nonneg_right (hmono j j' h1 h2 h3) hM0.le)
      have h' : (⌈lam j * M⌉ : ℚ) ≤ ⌈lam j' * M⌉ := by exact_mod_cast h
      exact div_le_div_of_nonneg_right h' (Nat.cast_nonneg M))
    (fun k js hjs hd => (Rat.cast_le (K := ℝ)).mp (by
      push_cast
      exact (hclaim k js hjs hd).trans (Finset.sum_le_sum fun i _ => hup (js i))))
  have hcertR : (11 / 26 - 1 / 24 + ∑ j ∈ Finset.Icc 1 ν, (11 / 26 - (lamQ j : ℝ))) / e ≤
      37 / 364 := by
    have := (Rat.cast_le (K := ℝ)).mpr hcert
    push_cast at this
    exact this
  -- The rounding costs at most `ν / M < ε`.
  have herr : ∑ j ∈ Finset.Icc 1 ν, (11 / 26 - lam j) ≤
      ∑ j ∈ Finset.Icc 1 ν, (11 / 26 - (lamQ j : ℝ)) + ν / M := by
    have h₁ : ∑ j ∈ Finset.Icc 1 ν, (11 / 26 - lam j) ≤
        ∑ j ∈ Finset.Icc 1 ν, ((11 / 26 - (lamQ j : ℝ)) + 1 / M) :=
      Finset.sum_le_sum fun j _ => by linarith [hclose j]
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul, mul_one_div] at h₁
    exact h₁
  have hνM : (ν : ℝ) / M < ε := by
    rw [div_lt_iff₀ hM0]
    rw [div_lt_iff₀ hε] at hM
    linarith
  have he1 : (1 : ℝ) ≤ e := by
    have : 1 ≤ e := by omega
    exact_mod_cast this
  calc (11 / 26 - 1 / 24 + ∑ j ∈ Finset.Icc 1 ν, (11 / 26 - lam j)) / e
      ≤ (11 / 26 - 1 / 24 + ∑ j ∈ Finset.Icc 1 ν, (11 / 26 - (lamQ j : ℝ)) + ν / M) / e :=
        div_le_div_of_nonneg_right (by linarith) he0.le
    _ = (11 / 26 - 1 / 24 + ∑ j ∈ Finset.Icc 1 ν, (11 / 26 - (lamQ j : ℝ))) / e +
        ν / M / e := add_div _ _ _
    _ < 37 / 364 + ε := by
        refine add_lt_add_of_le_of_lt hcertR ?_
        rw [div_lt_iff₀ he0]
        nlinarith [div_nonneg (Nat.cast_nonneg ν) hM0.le]

/-- The members of `S` in `[1, E]` are the union of the members of each label. -/
theorem sum_card_labelMembers (S : AddSubmonoid ℕ) (E e : ℕ) [NeZero e] :
    ∑ r : ZMod e, (labelMembers S E e r).card = semigroupPrefixCard S E := by
  classical
  unfold labelMembers semigroupPrefixCard
  rw [Finset.card_eq_sum_card_fiberwise (f := fun z : ℕ => (z : ZMod e)) (t := Finset.univ)
    fun _ _ => Finset.mem_univ _]
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 1
  ext z
  simp [and_assoc]

/-- **Unit normalization.** At `e = 9` a nonzero multiple of `3`, and at `e = 11, 13` any
nonzero label, is carried to the target label of `CertificateA` by a unit of `ZMod e`. -/
theorem exists_normalizingUnit (e : ℕ) (he : e ∈ ({9, 11, 13} : Finset ℕ)) (b : ZMod e)
    (hb : b ≠ 0) (h9 : e = 9 → ∃ x : ZMod e, b = 3 * x) :
    ∃ u u' : ZMod e, u * u' = 1 ∧ u * b = (if e = 9 then 3 else ((e - 1 : ℕ) : ZMod e)) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · obtain ⟨x, rfl⟩ := h9 rfl
    clear h9
    revert x
    decide +kernel
  · clear h9
    revert b
    decide +kernel
  · clear h9
    revert b
    decide +kernel

/-- **Large indices.** For indices `e ≥ 17` outside `{21, 35, 105}`, the label masses satisfy
`(μ 0 + ∑_{r ∈ L} μ r)/e ≤ 37/364`: each mass is at most `s` minus the scale of the least member
of its label, the scales sorted satisfy the rank claim, and `CertificateB` bounds them. -/
theorem pairCap_stepSix (hB : CertificateB) (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ)
    (P : ℝ → ℝ) (a : ℝ) (e : ℕ) (b : ZMod e) (C : Finset (ZMod e)) (θ : ℕ → ℝ) (μ : ZMod e → ℝ)
    (L : Finset (ZMod e)) (hP : StandingProfile U S P a) (heodd : Odd e) (h17 : 17 ≤ e)
    (hex : ¬ (e = 21 ∨ e = 35 ∨ e = 105)) (ha : 1 / 24 ≤ a) (h0C : (0 : ZMod e) ∈ C)
    (hCcard : 2 * C.card + 1 = e) (hθ : Tendsto (fun n => θ n / n) U (𝓝 0))
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (htail : ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod e) ∈ C → (1 / 2 - a) * n + θ n ≤ z → z ∈ S n)
    (hμ : ∀ r, Tendsto (fun n => (e * (labelMembers (S n) ⌊(11 / 26 : ℝ) * n⌋₊ e r).card : ℝ) / n) U
      (𝓝 (μ r)))
    (hmemL : ∀ {r}, r ∈ L ↔ r ≠ 0 ∧ 0 < μ r) (hLb : ∀ c ∈ C, b - c ∉ L)
    (hbCC : ∀ c₁ c₂, c₁ ∈ C → c₂ ∈ C → c₁ + c₂ ≠ b) (hpack : ∀ r, μ r ≤ 11 / 26 - a)
    (hndvd : ∀ d : ℕ, d ∣ 105 → (∀ᶠ n in (U : Filter ℕ), ¬ d ∣ n) → False) :
    (μ 0 + ∑ r ∈ L, μ r) / e ≤ 37 / 364 := by
  classical
  have : NeZero e := ⟨heodd.pos.ne'⟩
  have hl := hP.le_atTop
  have hconst (c : ℝ) : Tendsto (fun n : ℕ => c / (n : ℝ)) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat c).mono_left hl
  have hE : Tendsto (fun n : ℕ => (⌊(11 / 26 : ℝ) * n⌋₊ : ℝ) / n) U (𝓝 (11 / 26)) :=
    tendsto_div_of_abs_sub_le hl
      (Eventually.of_forall (abs_floor_sub_le (by norm_num : (0 : ℝ) ≤ 11 / 26)))
  -- The least member of each label in `[1, s n]`, and its scale.
  obtain ⟨m, hm⟩ : ∃ m : ZMod e → ℕ → ℕ, ∀ r n, m r n =
      if h : (labelMembers (S n) ⌊(11 / 26 : ℝ) * n⌋₊ e r).Nonempty then
        (labelMembers (S n) ⌊(11 / 26 : ℝ) * n⌋₊ e r).min' h else 0 := ⟨_, fun _ _ => rfl⟩
  have hmle (r : ZMod e) (n : ℕ) : m r n ≤ ⌊(11 / 26 : ℝ) * n⌋₊ := by
    rw [hm]
    split_ifs with h
    · exact (mem_labelMembers.mp (Finset.min'_mem _ h)).1.2
    · exact Nat.zero_le _
  have hlam (r : ZMod e) : ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧
      Tendsto (fun n => (m r n : ℝ) / n) U (𝓝 l) := by
    refine boundedTendsto U (fun n => (m r n : ℝ) / n) 0 1
      (Eventually.of_forall fun n => ⟨by positivity, ?_⟩)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have : m r n ≤ n := (hmle r n).trans (Nat.floor_le_of_le (by nlinarith))
    rw [div_le_one hn']
    exact_mod_cast this
  choose lamR hlam0 hlam1 hlamR using hlam
  clear hlam0 hlam1
  have hpres (r : ZMod e) (hr : r ∈ L) :
      ∀ᶠ n : ℕ in (U : Filter ℕ), (labelMembers (S n) ⌊(11 / 26 : ℝ) * n⌋₊ e r).Nonempty := by
    filter_upwards [(hμ r).eventually (lt_mem_nhds (hmemL.mp hr).2)] with n hn
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    rw [h0, Finset.card_empty, Nat.cast_zero, mul_zero, zero_div] at hn
    exact lt_irrefl 0 hn
  have hmin (r : ZMod e) (n : ℕ) (h : (labelMembers (S n) ⌊(11 / 26 : ℝ) * n⌋₊ e r).Nonempty) :
      m r n = (labelMembers (S n) ⌊(11 / 26 : ℝ) * n⌋₊ e r).min' h := by
    rw [hm, dite_eq_left h]
  have hmmem (r : ZMod e) (hr : r ∈ L) :
      ∀ᶠ n : ℕ in (U : Filter ℕ), m r n ∈ labelMembers (S n) ⌊(11 / 26 : ℝ) * n⌋₊ e r :=
    (hpres r hr).mono fun n h => by rw [hmin r n h]; exact Finset.min'_mem _ h
  have hlamA (r : ZMod e) (hr : r ∈ L) : a ≤ lamR r := by
    refine le_of_eventually_le_div hP.scale (hlamR r) ((hmmem r hr).mono fun n h => ?_)
    obtain ⟨⟨h1, -⟩, hS, -⟩ := mem_labelMembers.mp h
    have : leastPositive (S n) ≤ m r n := Nat.sInf_le ⟨h1, hS⟩
    exact_mod_cast this
  have hlams (r : ZMod e) : lamR r ≤ 11 / 26 :=
    le_of_eventually_le_div (hlamR r) hE (Eventually.of_forall fun n => by
      exact_mod_cast hmle r n)
  -- A label's members lie in `[m_r, s n]`, so `μ r ≤ s - λ_r`.
  have hμlam (r : ZMod e) (hr : r ∈ L) : μ r ≤ 11 / 26 - lamR r := by
    have hbound : ∀ᶠ n : ℕ in (U : Filter ℕ),
        (e : ℝ) * (labelMembers (S n) ⌊(11 / 26 : ℝ) * n⌋₊ e r).card ≤
          max 0 ((⌊(11 / 26 : ℝ) * n⌋₊ : ℝ) - m r n + e) := by
      filter_upwards [hpres r hr] with n hne
      have := mul_card_le_of_modEq (F := labelMembers (S n) ⌊(11 / 26 : ℝ) * n⌋₊ e r) (A := m r n)
        (B := ⌊(11 / 26 : ℝ) * n⌋₊)
        (fun z hz => ⟨by rw [hmin r n hne]; exact_mod_cast Finset.min'_le _ z hz,
          by exact_mod_cast (mem_labelMembers.mp hz).1.2⟩)
        fun z hz z' hz' => (ZMod.natCast_eq_natCast_iff z z' e).mp
          ((mem_labelMembers.mp hz).2.2.trans (mem_labelMembers.mp hz').2.2.symm)
      exact_mod_cast this
    have := le_of_eventually_le_div (hμ r)
      (tendsto_max_div (hconst 0) (tendsto_add_div (tendsto_sub_div hE (hlamR r)) (hconst e)))
      hbound
    rw [add_zero, max_eq_right (by linarith [hlams r])] at this
    exact this
  -- Sort the labels of `L` by scale.
  set ν := L.card with hν
  set f : Fin ν → ℝ := fun i => lamR (L.equivFin.symm i) with hf
  have hσ : Monotone (f ∘ Tuple.sort f) := Tuple.monotone_sort f
  obtain ⟨r, hr⟩ : ∃ r : ℕ → ZMod e, ∀ j (h : 1 ≤ j ∧ j ≤ ν),
      r j = L.equivFin.symm (Tuple.sort f ⟨j - 1, by omega⟩) :=
    ⟨fun j => if h : 1 ≤ j ∧ j ≤ ν then L.equivFin.symm (Tuple.sort f ⟨j - 1, by omega⟩) else 0,
      fun j h => dite_eq_left h⟩
  have hrL (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ ν) : r j ∈ L := by
    rw [hr j ⟨h1, h2⟩]
    exact (L.equivFin.symm _).2
  have hrinj (j j' : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ ν) (h1' : 1 ≤ j') (h2' : j' ≤ ν)
      (h : r j = r j') : j = j' := by
    rw [hr j ⟨h1, h2⟩, hr j' ⟨h1', h2'⟩] at h
    have := (Tuple.sort f).injective (L.equivFin.symm.injective (Subtype.ext h))
    rw [Fin.mk.injEq] at this
    omega
  have hrmono (j j' : ℕ) (h1 : 1 ≤ j) (hjj' : j ≤ j') (h2' : j' ≤ ν) :
      lamR (r j) ≤ lamR (r j') := by
    rw [hr j ⟨h1, by omega⟩, hr j' ⟨by omega, h2'⟩]
    exact hσ (Fin.mk_le_mk.mpr (by omega))
  -- The rank bound and `CertificateB`.
  have hrank := pairCapRank U S P a (11 / 26) e b C θ ν r (fun j => lamR (r j)) hP heodd
    (by norm_num) h0C hCcard hθ hb htail
    (fun j h1 h2 => ⟨(hmemL.mp (hrL j h1 h2)).1, m (r j), hmmem _ (hrL j h1 h2), hlamR _⟩)
    (fun j j' h1 hlt h2 => ⟨fun h => by
      have := hrinj j j' h1 (by omega) (by omega) h2 h
      omega, hrmono j j' h1 hlt.le h2⟩)
  have h2ν : 2 * ν + 1 ≤ e := by
    have hdisj : Disjoint L (C.image (fun c => b - c)) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx'
      exact hLb c hc hx
    have h0 : (0 : ZMod e) ∉ L ∪ C.image (fun c => b - c) := by
      rw [Finset.mem_union, not_or]
      refine ⟨fun h => (hmemL.mp h).1 rfl, fun h => ?_⟩
      obtain ⟨c, hc, hc0⟩ := Finset.mem_image.mp h
      have hcb : c = b := (sub_eq_zero.mp hc0).symm
      exact hbCC c 0 hc h0C (by rw [add_zero, hcb])
    have := Finset.card_le_univ (insert 0 (L ∪ C.image (fun c => b - c)))
    rw [Finset.card_insert_of_notMem h0, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ sub_right_injective, ZMod.card] at this
    omega
  have hcert := certificateB_real hB e heodd h17
    (by simp only [Finset.mem_insert, Finset.mem_singleton]; exact hex) ν (fun j => lamR (r j)) h2ν
    (fun j h1 h2 => ha.trans (hlamA _ (hrL j h1 h2))) hrmono
    (fun k js hjs hd => by
      have := hrank k js hjs fun d hd1 hdvd hnd => hd d hd1 hdvd fun h105 => hndvd d h105 hnd
      linarith)
  -- Compare the masses with the scales.
  have hsumL : ∑ x ∈ L, μ x ≤ ∑ j ∈ Finset.Icc 1 ν, (11 / 26 - lamR (r j)) := by
    calc ∑ x ∈ L, μ x ≤ ∑ x ∈ L, (11 / 26 - lamR x) := Finset.sum_le_sum fun x hx => hμlam x hx
      _ = ∑ j ∈ Finset.Icc 1 ν, (11 / 26 - lamR (r j)) := by
        symm
        refine Finset.sum_bij (fun j _ => r j)
          (fun j hj => hrL j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2)
          (fun j hj j' hj' h => hrinj j j' (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2
            (Finset.mem_Icc.mp hj').1 (Finset.mem_Icc.mp hj').2 h)
          (fun x hx => ?_) fun j _ => rfl
        set i := (Tuple.sort f).symm (L.equivFin ⟨x, hx⟩) with hi
        refine ⟨i.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        rw [hr _ ⟨by omega, by omega⟩]
        have hi' : (⟨i.val + 1 - 1, by omega⟩ : Fin ν) = i := Fin.ext (by simp)
        rw [hi', hi, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  have he0 : (0 : ℝ) < e := by
    have : 0 < e := by omega
    exact_mod_cast this
  calc (μ 0 + ∑ r ∈ L, μ r) / e
      ≤ (11 / 26 - 1 / 24 + ∑ j ∈ Finset.Icc 1 ν, (11 / 26 - lamR (r j))) / e :=
        div_le_div_of_nonneg_right (by linarith [hpack 0]) he0.le
    _ ≤ 37 / 364 := hcert

/-- **Contradiction from an excess over the pair cap.** On multiples of `420` with `a ≥ 1/24`
and `P(11/26) > 37/364`, no pair of nonnegative cutoffs within the budget can have
`Z_Y(u) + Z_Y(v) > Y/2` at an actual period of scale `Y`. -/
theorem pairCap_false (hA : CertificateA) (hB : CertificateB) (U : Ultrafilter ℕ)
    (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ) (y : ℕ → ℕ) (Y u v : ℝ)
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) (hH : 37 / 364 < P (11 / 26))
    (ha : 1 / 24 ≤ a) (hy : IsActualPeriod U S y Y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hbud : 2 * (u + v) ≤ 1 + Y) (hgt : Y / 2 < windowMass P Y u + windowMass P Y v) : False := by
  classical
  have hl := hP.le_atTop
  have hconst (c : ℝ) : Tendsto (fun n : ℕ => c / (n : ℝ)) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat c).mono_left hl
  have hE : Tendsto (fun n : ℕ => (⌊(11 / 26 : ℝ) * n⌋₊ : ℝ) / n) U (𝓝 (11 / 26)) :=
    tendsto_div_of_abs_sub_le hl
      (Eventually.of_forall (abs_floor_sub_le (by norm_num : (0 : ℝ) ≤ 11 / 26)))
  have hEn (n : ℕ) : ⌊(11 / 26 : ℝ) * n⌋₊ ≤ n :=
    Nat.floor_le_of_le (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  -- Steps 1–2: saturation and tails.
  obtain ⟨e, b, C, θ, heodd, -, hb0, h0C, hCcard, hbC, hθ, hb, htail⟩ :=
    pairSaturation U S P a y Y u v (windowMass P Y u + windowMass P Y v - Y / 2) hP
      (h420.mono fun n h => (by norm_num : 2 ∣ 420).trans h) hy hu hv hbud (by ring)
      (by linarith)
  have hbCC (c₁ c₂ : ZMod e) (h₁ : c₁ ∈ C) (h₂ : c₂ ∈ C) : c₁ + c₂ ≠ b := fun h =>
    hbC (Finset.mem_add.mpr ⟨c₁, h₁, c₂, h₂, h⟩)
  clear hbC
  have he1 : 1 ≤ e := heodd.pos
  have : NeZero e := ⟨heodd.pos.ne'⟩
  -- The scale lies in `[1/24, min(Y, 11/26)]`.
  have hYa : a ≤ Y := by
    refine le_of_eventually_le_div hP.scale hy.tendsto ?_
    filter_upwards [hy.mem, hy.tendsto.eventually (lt_mem_nhds hy.pos)] with n hyS hyn
    have hy0 : 0 < y n := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, Nat.cast_zero, zero_div] at hyn
      exact lt_irrefl 0 hyn
    have : leastPositive (S n) ≤ y n := Nat.sInf_le ⟨hy0, hyS⟩
    exact_mod_cast this
  have has : a ≤ 11 / 26 := by
    by_contra h
    push Not at h
    have := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale (11 / 26) h.le
    linarith
  -- `e ∤ 105`, since `420 ∣ n` and `b ≠ 0`.
  have hndvd (d : ℕ) (hd : d ∣ 105) (hnd : ∀ᶠ n in (U : Filter ℕ), ¬ d ∣ n) : False := by
    obtain ⟨n, hn, hnd⟩ := (h420.and hnd).exists
    exact hnd (hd.trans ((by norm_num : 105 ∣ 420).trans hn))
  have he105 : ¬ e ∣ 105 := fun hd => hndvd e hd (hb.mono fun n hn hen => hb0 (by
    rw [← hn, ZMod.natCast_eq_zero_iff]
    exact hen))
  have htail' : ∀ᶠ n in (U : Filter ℕ), ∀ z : ℕ, (z : ZMod e) ∈ C →
      (1 / 2 - a) * n + θ n ≤ z → z ∈ S n := by
    filter_upwards [htail] with n ht z hz hzh
    refine ht z hz ?_
    have := mul_le_mul_of_nonneg_right (show 1 / 2 - Y ≤ 1 / 2 - a by linarith)
      (Nat.cast_nonneg (α := ℝ) n)
    linarith
  -- Step 4: the label masses and their rows.
  have hmass (r : ZMod e) : ∃ m : ℝ, 0 ≤ m ∧ m ≤ e ∧ Tendsto (fun n =>
      (e * (labelMembers (S n) ⌊(11 / 26 : ℝ) * n⌋₊ e r).card : ℝ) / n) U (𝓝 m) := by
    refine boundedTendsto U
      (fun n => (e * (labelMembers (S n) ⌊(11 / 26 : ℝ) * n⌋₊ e r).card : ℝ) / n) 0 e
      (Eventually.of_forall fun n => ⟨by positivity, ?_⟩)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hcard : (labelMembers (S n) ⌊(11 / 26 : ℝ) * n⌋₊ e r).card ≤ n := by
      refine (Finset.card_le_card fun z hz => ?_).trans ((Nat.card_Icc 1 n).le.trans (by omega))
      obtain ⟨⟨h1, hzE⟩, -⟩ := mem_labelMembers.mp hz
      exact Finset.mem_Icc.mpr ⟨h1, hzE.trans (hEn n)⟩
    rw [div_le_iff₀ hn']
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (Nat.cast_nonneg e)
  choose μ hμ0 hμe hμ using hmass
  clear hμe
  obtain ⟨hempty, hpack, hii, hiii, hiv⟩ := pairCapRows U S P a (11 / 26) (1 / 2 - a) e b C θ μ
    hP he1 (by norm_num) (by linarith) (by linarith) has h0C hθ hb htail' hμ
  -- The sum of all label masses is `e P(s)`.
  have hPs : P (11 / 26) * e = ∑ r, μ r := by
    refine tendsto_nhds_unique (((hP.tendsto (11 / 26)).mul_const (e : ℝ)).congr fun n => ?_)
      ((tendsto_finsetSum _ fun r _ => hμ r).congr fun n => (Finset.sum_div _ _ _).symm)
    simp only [prefixDensity]
    rw [← Finset.mul_sum, ← Nat.cast_sum, sum_card_labelMembers]
    ring
  -- The nonzero labels of positive mass.
  set L := Finset.univ.filter (fun r : ZMod e => r ≠ 0 ∧ 0 < μ r) with hL
  have hmemL {r : ZMod e} : r ∈ L ↔ r ≠ 0 ∧ 0 < μ r := by simp [hL]
  have hsumL : ∑ r, μ r = μ 0 + ∑ r ∈ L, μ r := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
    congr 1
    refine (Finset.sum_subset (fun r hr => Finset.mem_erase.mpr ⟨(hmemL.mp hr).1,
      Finset.mem_univ _⟩) fun r hr hrL => ?_).symm
    have hr0 := (Finset.mem_erase.mp hr).1
    have : ¬ 0 < μ r := fun h => hrL (hmemL.mpr ⟨hr0, h⟩)
    linarith [hμ0 r]
  have hLb (c : ZMod e) (hc : c ∈ C) : b - c ∉ L := fun h => by
    have := (hmemL.mp h).2
    rw [hempty c hc] at this
    exact lt_irrefl 0 this
  -- The bound of the certificates.
  have hfinal : (μ 0 + ∑ r ∈ L, μ r) / e ≤ 37 / 364 := by
    have hsmall : ∀ e' < 17, e' % 2 = 1 → ¬ e' ∣ 105 → e' = 9 ∨ e' = 11 ∨ e' = 13 := by decide
    rcases lt_or_ge e 17 with h17 | h17
    · -- Step 5: indices `9, 11, 13`.
      have he3 : e ∈ ({9, 11, 13} : Finset ℕ) := by
        have := hsmall e h17 (Nat.odd_iff.mp heodd) he105
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact this
      obtain ⟨u, u', huu, hub⟩ := exists_normalizingUnit e he3 b hb0 fun he9 => by
        obtain ⟨n, hn, hbn⟩ := (h420.and hb).exists
        obtain ⟨m, rfl⟩ : 3 ∣ n := (by norm_num : 3 ∣ 420).trans hn
        exact ⟨m, by rw [← hbn]; push_cast; ring⟩
      have hu'u : u' * u = 1 := by rw [mul_comm]; exact huu
      have hcancel (x : ZMod e) : u' * (u * x) = x := by rw [← mul_assoc, hu'u, one_mul]
      have hinj : Function.Injective (fun x : ZMod e => u * x) := fun x x' h => by
        rw [← hcancel x, ← hcancel x']
        exact congrArg (u' * ·) h
      have hu'b : u' * (if e = 9 then 3 else ((e - 1 : ℕ) : ZMod e)) = b := by
        rw [← hub, hcancel]
      -- The image word `w'` has preimage `u' w'`.
      have hpre {k : ℕ} (w : Fin k → ZMod e) (hw : ∀ i, w i ∈ L.image (fun x => u * x))
          (i : Fin k) : u' * w i ∈ L := by
        obtain ⟨p, hp, hpw⟩ := Finset.mem_image.mp (hw i)
        rw [← hpw, hcancel]
        exact hp
      have hsumw {k : ℕ} (w : Fin k → ZMod e)
          (hwb : ∑ i, w i = (if e = 9 then 3 else ((e - 1 : ℕ) : ZMod e))) :
          ∑ i, u' * w i = b := by
        rw [← Finset.mul_sum, hwb, hu'b]
      have hcert := certificateA_real hA e he3 (C.image (fun x => u * x))
        (L.image (fun x => u * x)) (fun x => μ (u' * x))
        (Finset.mem_image.mpr ⟨0, h0C, mul_zero u⟩)
        (by rw [Finset.card_image_of_injective _ hinj]; exact hCcard)
        (by
          rw [Finset.disjoint_left]
          intro x hx hx'
          obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨y', hy', hxy⟩ := Finset.mem_image.mp hx'
          obtain ⟨c₂, hc₂, rfl⟩ := Finset.mem_image.mp hy'
          apply hbCC c₁ c₂ hc₁ hc₂
          have := congrArg (u' * ·) hxy
          simp only [mul_sub, hu'b, hcancel] at this
          rw [← this]
          ring)
        (by
          rw [Finset.disjoint_left]
          intro x hx hx'
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨y', hy', hxy⟩ := Finset.mem_image.mp hx'
          obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hy'
          apply hLb c hc
          have := congrArg (u' * ·) hxy
          simp only [mul_sub, hu'b, hcancel] at this
          rw [this]
          exact hp)
        (fun h0 => by
          obtain ⟨p, hp, hp0⟩ := Finset.mem_image.mp h0
          have := congrArg (u' * ·) hp0
          simp only [hcancel, mul_zero] at this
          exact (hmemL.mp hp).1 this)
        (fun x => hμ0 _)
        (fun x _ => by linarith [hpack (u' * x)])
        (fun k w hk _ hw hwC => by
          have hC' : b - ∑ i, u' * w i ∈ C := by
            obtain ⟨c, hc, hcw⟩ := Finset.mem_image.mp hwC
            have := congrArg (u' * ·) hcw
            simp only [mul_sub, hu'b, hcancel, Finset.mul_sum] at this
            rw [← this]
            exact hc
          have := hii k (fun i => u' * w i) hk (fun i => hmemL.mp (hpre w hw i)) hC'
          linarith)
        (fun k w hk _ hw hwb => by
          have := hiii k (fun i => u' * w i) hk (fun i => hmemL.mp (hpre w hw i)) (hsumw w hwb)
          rw [mul_zero]
          have hm : max 0 (1 / 2 - a - 11 / 26) ≤ max 0 ((11 : ℝ) / 24 - 11 / 26) :=
            max_le_max le_rfl (by linarith)
          linarith)
        (fun k w hk _ hw hwb hwC => by
          obtain ⟨i, hi⟩ := hwC
          have hiC : u' * w i ∈ C := by
            obtain ⟨c, hc, hcw⟩ := Finset.mem_image.mp hi
            rw [← hcw, hcancel]
            exact hc
          have := hiv k (fun i => u' * w i) hk (fun i => hmemL.mp (hpre w hw i)) (hsumw w hwb)
            ⟨i, hiC⟩
          have hm₁ : max 0 (1 / 2 - a - 11 / 26) ≤ max 0 ((11 : ℝ) / 24 - 11 / 26) :=
            max_le_max le_rfl (by linarith)
          have hm₂ : max 0 (1 - ((k : ℝ) - 1) * (11 / 26) - a) ≤
              max 0 (1 - ((k : ℝ) - 1) * (11 / 26) - 1 / 24) :=
            max_le_max le_rfl (by linarith)
          linarith)
      rw [Finset.sum_image fun x _ x' _ h => hinj h, mul_zero] at hcert
      simp only [hcancel] at hcert
      exact hcert
    · -- Step 6: indices `e ≥ 17`.
      have hex : ¬ (e = 21 ∨ e = 35 ∨ e = 105) := by
        rintro (h | h | h) <;> rw [h] at he105 <;> norm_num at he105
      exact pairCap_stepSix hB U S P a e b C θ μ L hP heodd h17 hex ha h0C hCcard hθ hb htail'
        hμ hmemL hLb hbCC hpack hndvd
  have hPeq : P (11 / 26) = (μ 0 + ∑ r ∈ L, μ r) / e := by
    rw [← hsumL, ← hPs]
    field_simp
  linarith

/-- **Pair cap.** Apply `CertificateA` and `CertificateB` to the two index ranges. -/
theorem pairCap (hA : CertificateA) (hB : CertificateB) : PairCap := by
  intro U S P a y Y hP h420 hH ha hy
  have hl := hP.le_atTop
  obtain ⟨-, hLip, -⟩ := windowMassBounds (U : Filter ℕ) S P y Y hP.toIsProfile hy
  have hcap (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hbud : 2 * (u + v) ≤ 1 + Y) :
      windowMass P Y u + windowMass P Y v ≤ Y / 2 := by
    by_contra hgt
    push Not at hgt
    exact pairCap_false hA hB U S P a y Y u v hP h420 hH ha hy hu hv hbud hgt
  refine ⟨hcap, fun u v hu hv => ?_⟩
  -- (b) Trim the cutoffs down to the budget, at unit cost per unit of length.
  rcases le_or_gt (u + v) ((1 + Y) / 2) with h | h
  · rw [max_eq_left (by linarith)]
    linarith [hcap u v hu hv (by linarith)]
  · have hY := hy.pos
    set τ := u + v - (1 + Y) / 2 with hτ
    have hmin0 : 0 ≤ min u τ := le_min hu (by linarith)
    have h₁ := hLip (u - min u τ) u (by linarith)
    have h₂ := hLip (v - (τ - min u τ)) v (by linarith [min_le_left u τ, min_le_right u τ])
    have h₃ := hcap (u - min u τ) (v - (τ - min u τ)) (by linarith [min_le_left u τ])
      (by rcases min_choice u τ with hm | hm <;> rw [hm] <;> linarith) (by linarith)
    rw [max_eq_right (by linarith)]
    linarith

end Erdos361.Shared
