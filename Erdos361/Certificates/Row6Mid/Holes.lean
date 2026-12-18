module

public import Erdos361.Certificates.Cert8A.Holes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The forbidden holes with the pair caps below the period `1`

`Cert8A.hole_forbidden` takes the pair cap at every actual period. Family 3 uses it only at
its own scale `ζ`, and its gates keep `ζ` below `1` when `4s > 1`, `4B < 1` and `2B < s`:

* family 3 at `s`: `(2K - 1) ζ ≥ 4s - 1 > 0` forces `K ≥ 1`, so `ζ ≤ K ζ ≤ 4B < 1`;
* family 3 with the reflected shells: the two shell gates add up to `ζ / 4 + s - 1/4 ≤ 2B`, so
  `ζ ≤ 8B - 4s + 1 < 1`.

Family 2 uses the cap at the least scale `a < 1`. So the holes stay forbidden with the pair caps
at the actual periods below `1` only (`ShortCaps`), which is what row 6 has
(`Row6.windowPairCap`). -/

@[expose] public section

open Filter Topology

namespace Erdos361.Certificates.Row6Mid

open Erdos361 Erdos361.Shared Cert8A

/-- The pair cap at every actual period below `1`. -/
def ShortCaps (l : Filter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) : Prop :=
  ∀ (y : ℕ → ℕ) (Y : ℝ), IsActualPeriod l S y Y → Y < 1 → WindowPairCap P Y

/-! ## Family 3 with the cap at its own scale -/

/-- The normalized limit of the signed target `n - j z n - p x n`. -/
private theorem tendsto_signedTarget {l : Filter ℕ} (hl : l ≤ atTop) {z x : ℕ → ℕ}
    {ζ a : ℝ} (hz : Tendsto (fun n => (z n : ℝ) / n) l (𝓝 ζ))
    (hx : Tendsto (fun n => (x n : ℝ) / n) l (𝓝 a)) (j p : ℕ) :
    Tendsto (fun n : ℕ => (((n : ℤ) - ((j * z n + p * x n : ℕ) : ℤ) : ℤ) : ℝ) / n) l
      (𝓝 (2 * ((1 - j * ζ - p * a) / 2))) := by
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) l (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hl (Eventually.of_forall fun n => by simp)
  rw [show 2 * ((1 - j * ζ - p * a) / 2) = 1 - j * ζ - p * a by ring]
  refine ((hone.sub (hz.const_mul (j : ℝ))).sub (hx.const_mul (p : ℝ))).congr fun n => ?_
  push_cast
  ring

/-- The shell bound about the omitted signed target `n - j z n - p x n`, for
members `z n` and `x n`. -/
private theorem shell_signedTarget {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} (hP : IsProfile l S P) (homits : ∀ᶠ n in l, n ∉ S n) {z x : ℕ → ℕ}
    {ζ a : ℝ} (hzS : ∀ᶠ n in l, z n ∈ S n) (hxS : ∀ᶠ n in l, x n ∈ S n)
    (hz : Tendsto (fun n => (z n : ℝ) / n) l (𝓝 ζ))
    (hx : Tendsto (fun n => (x n : ℝ) / n) l (𝓝 a)) (j p : ℕ) {T s : ℝ} (hT : 0 ≤ T)
    (hTs : T ≤ s) :
    P s - P T ≤ max ((1 - j * ζ - p * a) / 2 - T) (s - (1 - j * ζ - p * a) / 2) := by
  have homit : ∀ᶠ n in l, ¬ MemInt (S n) ((n : ℤ) - ((j * z n + p * x n : ℕ) : ℤ)) := by
    filter_upwards [homits, hzS, hxS] with n hn hzn hxn
    have hjz : j * z n ∈ S n := by simpa only [smul_eq_mul] using (S n).nsmul_mem hzn j
    have hpx : p * x n ∈ S n := by simpa only [smul_eq_mul] using (S n).nsmul_mem hxn p
    exact not_memInt_sub hn ((S n).add_mem hjz hpx)
  exact reflectedShell hP hT hTs fun α β hα hαβ =>
    pairCountOmittedLimit hP homit (tendsto_signedTarget hP.le_atTop hz hx j p) hα hαβ

/-- **Family 3 at `s` with caps below `1`.** When `4s > 1` and `4B < 1`, the
gates of family 3 at `s` keep `ζ` below `1`, so the cap at `ζ` suffices. -/
theorem limitFree_family3s_short {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s B : ℝ} (hP : StandingProfile U S P a) (hcaps : ShortCaps U S P) (hB : B < P s)
    (hs : 1 < 4 * s) (hB4 : 4 * B < 1) {K : ℕ} {ζ : ℝ} (hζ : 0 < ζ) (g₁ : 2 * s ≤ 1 + ζ)
    (g₂ : s - K * ζ ≤ a) (g₃ : 4 * s - 1 ≤ (2 * K - 1) * ζ) (g₄ : K * ζ / 4 ≤ B) :
    LimitFree U S ζ := by
  have hK : (1 : ℝ) ≤ K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · rw [h, Nat.cast_zero] at g₃
      linarith
    · exact_mod_cast h
  have hζ1 : ζ < 1 := by nlinarith
  intro z hz hlim
  have := pairedPrefix hP hζ.le (hcaps z ζ ⟨hz, hlim, hζ⟩ hζ1) g₁ g₂ g₃
  linarith

/-- **Family 3 with reflected shells and caps below `1`.** When `2B < s`, the shell gates of
family 3 keep `ζ` below `1`, so the cap at `ζ` suffices. -/
theorem limitFree_family3t_short {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s B : ℝ} (hP : StandingProfile U S P a) (ha : 0 < a) (hcaps : ShortCaps U S P)
    (hB : B < P s) (hBs : 2 * B < s) {K j p : ℕ} {ζ : ℝ} (hζ : 0 < ζ)
    (g₀ : 0 ≤ 1 + (2 * K - 1) * ζ) (g₁ : (1 + (2 * K - 1) * ζ) / 4 ≤ s)
    (g₂ : (1 + (2 * K - 1) * ζ) / 2 ≤ 1 + ζ) (g₃ : (1 + (2 * K - 1) * ζ) / 4 - K * ζ ≤ a)
    (g₄ : K * ζ / 4 + ((1 - j * ζ - p * a) / 2 - (1 + (2 * K - 1) * ζ) / 4) ≤ B)
    (g₅ : K * ζ / 4 + (s - (1 - j * ζ - p * a) / 2) ≤ B) : LimitFree U S ζ := by
  have hζ1 : ζ < 1 := by linarith
  have hx := leastPositive_actualPeriod hP ha
  intro z hz hlim
  have hPT := pairedPrefix hP hζ.le (hcaps z ζ ⟨hz, hlim, hζ⟩ hζ1)
    (T := (1 + (2 * K - 1) * ζ) / 4) (by linarith) g₃ (by linarith)
  have hsh := shell_signedTarget hP.toIsProfile hP.omits hz hx.mem hlim hx.tendsto j p
    (by linarith) g₁
  have hmax := max_le (a := (1 - j * ζ - p * a) / 2 - (1 + (2 * K - 1) * ζ) / 4)
    (b := s - (1 - j * ζ - p * a) / 2) (c := B - K * ζ / 4) (by linarith) (by linarith)
  linarith

/-! ## Pieces and holes -/

/-- The pulled-back end of a family interval is affine in the scale. -/
private theorem pull_lerp (f : Aff) (h j : ℕ) (μ x₀ x₁ : ℝ) :
    (f.real (lerp μ x₀ x₁) - j * lerp μ x₀ x₁) / h =
      lerp μ ((f.real x₀ - j * x₀) / h) ((f.real x₁ - j * x₁) / h) := by
  rw [Aff.real_lerp]
  unfold lerp
  ring

/-- **A piece excludes its points, with the caps below `1`.** As `Cert8A.piece_limitFree`, for
`a < 1`, `4s > 1`, `4B < 1` and `2B < s`. -/
theorem piece_limitFree {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (ha : 0 < a) (ha1 : a < 1) (hcaps : ShortCaps U S P)
    {s B : NQ} (hB : (B.val : ℝ) < P s.val) (hs : 1 < 4 * (s.val : ℝ))
    (hB4 : 4 * (B.val : ℝ) < 1) (hBs : 2 * (B.val : ℝ) < s.val) {pc : Piece} {x₀ x₁ : NQ}
    {Q₀ Q₁ : ℕ} (hQ₀ : 0 < Q₀) (hQ₁ : 0 < Q₁) {lu₀ lu₁ : ℕ × ℕ}
    (h₀ : pc.ok s B x₀ Q₀ lu₀ = true) (h₁ : pc.ok s B x₁ Q₁ lu₁ = true) {μ : ℝ} (hμ₀ : 0 ≤ μ)
    (hμ₁ : μ ≤ 1) (hμa : a = lerp μ x₀.val x₁.val) {ζ : ℝ}
    (hlo : lerp μ ((lu₀.1 : ℝ) / Q₀) ((lu₁.1 : ℝ) / Q₁) ≤ ζ)
    (hhi : ζ ≤ lerp μ ((lu₀.2 : ℝ) / Q₀) ((lu₁.2 : ℝ) / Q₁))
    (hopen : pc.src.closed = true ∨ (lerp μ ((lu₀.1 : ℝ) / Q₀) ((lu₁.1 : ℝ) / Q₁) < ζ ∧
      ζ < lerp μ ((lu₀.2 : ℝ) / Q₀) ((lu₁.2 : ℝ) / Q₁))) : LimitFree U S ζ := by
  obtain ⟨hh, hpos₀, hg₀, hG₀, hL₀, hU₀⟩ := Piece.ok_real h₀ hQ₀
  obtain ⟨-, hpos₁, hg₁, hG₁, hL₁, hU₁⟩ := Piece.ok_real h₁ hQ₁
  have hx := leastPositive_actualPeriod hP ha
  have hh' : (0 : ℝ) < pc.h := by exact_mod_cast hh
  -- the pulled-back family interval holds the piece at `a`
  have hLa : ((pc.src.parts s B).1.real a - pc.j * a) / pc.h ≤
      lerp μ ((lu₀.1 : ℝ) / Q₀) ((lu₁.1 : ℝ) / Q₁) := by
    rw [hμa, pull_lerp]
    exact lerp_le hμ₀ hμ₁ hL₀ hL₁
  have hUa : lerp μ ((lu₀.2 : ℝ) / Q₀) ((lu₁.2 : ℝ) / Q₁) ≤
      ((pc.src.parts s B).2.1.real a - pc.j * a) / pc.h := by
    rw [hμa, pull_lerp]
    exact lerp_le hμ₀ hμ₁ hU₀ hU₁
  have hζ : 0 < ζ := (lerp_pos hμ₀ hμ₁
    (div_pos (by exact_mod_cast hpos₀) (by exact_mod_cast hQ₀))
    (div_pos (by exact_mod_cast hpos₁) (by exact_mod_cast hQ₁))).trans_le hlo
  -- the pulled-back point
  set ζ' := (pc.h : ℝ) * ζ + pc.j * a with hζ'
  have hζ'pos : 0 < ζ' := by
    have : (0 : ℝ) ≤ pc.j * a := by positivity
    have : (0 : ℝ) < pc.h * ζ := by positivity
    linarith
  have hL' : (pc.src.parts s B).1.real a ≤ ζ' := by
    have := hLa.trans hlo
    rw [div_le_iff₀ hh'] at this
    linarith
  have hU' : ζ' ≤ (pc.src.parts s B).2.1.real a := by
    have := hhi.trans hUa
    rw [le_div_iff₀ hh'] at this
    linarith
  have hgates (g : Aff) (hg : g ∈ (pc.src.parts s B).2.2.1) : 0 ≤ g.real a := by
    have := lerp_le hμ₀ hμ₁ (hg₀ g hg) (hg₁ g hg)
    rwa [lerp_const, ← Aff.real_lerp, ← hμa] at this
  have hGates (g : Aff2) (hg : g ∈ (pc.src.parts s B).2.2.2) : 0 ≤ g.real ζ' a := by
    have hlow := lerp_le hμ₀ hμ₁ (hG₀ g hg).1 (hG₁ g hg).1
    have hupp := lerp_le hμ₀ hμ₁ (hG₀ g hg).2 (hG₁ g hg).2
    rw [lerp_const, ← Aff2.real_comp_lerp, ← hμa] at hlow hupp
    exact g.real_nonneg_of_between hlow hupp hL' hU'
  apply LimitFree.of_pullback hx.mem hx.tendsto pc.h pc.j
  rcases pc with ⟨src, h, j⟩
  cases src with
  | fam2 K branch =>
    have hstrict : (Source.fam2 K branch).closed = false := rfl
    rcases hopen with hopen | ⟨hlt, hgt⟩
    · rw [hstrict] at hopen
      exact absurd hopen Bool.false_ne_true
    have hL'' : (Source.parts s B (.fam2 K branch)).1.real a < ζ' := by
      have := hLa.trans_lt hlt
      rw [div_lt_iff₀ hh'] at this
      simp only [hζ']
      linarith
    have hU'' : ζ' < (Source.parts s B (.fam2 K branch)).2.1.real a := by
      have := hgt.trans_le hUa
      rw [lt_div_iff₀ hh'] at this
      simp only [hζ']
      linarith
    simp only [Source.parts, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hgates
    obtain ⟨g₀, g₁, g₂, g₃, g₄⟩ := hgates
    simp only [Source.parts, Aff.real_sub, Aff.real_add, Aff.real_smul, Aff.real_const,
      Aff.real_scale, Aff.real_mk, SQ.val_sub, SQ.val_ofNat, SQ.val_ofNQ, SQ.val_nsmul,
      SQ.val_negate] at hL'' hU'' g₀ g₁ g₂ g₃ g₄
    push_cast at hL'' hU'' g₀ g₁ g₂ g₃ g₄
    simp only [val_frac _ (by norm_num : 0 < 4), val_twoKm1] at hL'' hU'' g₀ g₁ g₂ g₃ g₄
    exact limitFree_family2 hP ha (hcaps _ _ hx ha1) hB (K := K)
      (T := (fam2Cutoff s K branch).real a) g₀ (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
  | fam3s K L₀ L₁ U₀ U₁ =>
    simp only [Source.parts, gates3s, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hGates
    obtain ⟨g₁, g₂, g₃, g₄⟩ := hGates
    simp only [Aff2.real, SQ.val_sub, SQ.val_ofNat, SQ.val_ofNQ, SQ.val_nsmul,
      SQ.val_negate] at g₁ g₂ g₃ g₄
    push_cast at g₁ g₂ g₃ g₄
    simp only [val_frac _ (by norm_num : 0 < 4), val_twoKm1] at g₁ g₂ g₃ g₄
    exact limitFree_family3s_short hP hcaps hB hs hB4 (K := K) hζ'pos (by linarith)
      (by linarith) (by linarith) (by linarith)
  | fam3t K j' p' L₀ L₁ U₀ U₁ =>
    simp only [Source.parts, gates3t, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hGates
    obtain ⟨g₀, g₁, g₂, g₃, g₄, g₅⟩ := hGates
    simp only [Aff2.real, SQ.val_add, SQ.val_sub, SQ.val_ofNat, SQ.val_ofNQ, SQ.val_divNat,
      SQ.val_negate] at g₀ g₁ g₂ g₃ g₄ g₅
    push_cast at g₀ g₁ g₂ g₃ g₄ g₅
    simp only [val_frac _ (by norm_num : 0 < 4), val_frac _ (by norm_num : 0 < 2), val_twoKm1,
      Nat.cast_one] at g₀ g₁ g₂ g₃ g₄ g₅
    exact limitFree_family3t_short hP ha hcaps hB hBs (K := K) (j := j') (p := p') hζ'pos
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

/-- **A hole is forbidden, with the caps below `1`.** As `Cert8A.hole_forbidden`, for `a < 1`,
`4s > 1`, `4B < 1` and `2B < s`. -/
theorem hole_forbidden {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (ha : 0 < a) (ha1 : a < 1) (hcaps : ShortCaps U S P)
    {s B : NQ} (hB : (B.val : ℝ) < P s.val) (hs : 1 < 4 * (s.val : ℝ))
    (hB4 : 4 * (B.val : ℝ) < 1) (hBs : 2 * (B.val : ℝ) < s.val) {holes : List (List Piece)}
    {f₀ f₁ : Frame} (hQ₀ : 0 < f₀.Q) (hQ₁ : 0 < f₁.Q)
    (h₀ : holesOK s B f₀.x f₀.Q holes f₀.pieces = true)
    (h₁ : holesOK s B f₁.x f₁.Q holes f₁.pieces = true) {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ ≤ 1)
    (hμa : a = lerp μ f₀.x.val f₁.x.val) {f : ℕ} (hf : f < holes.length) :
    ForbiddenInterval U S
      (lerp μ ((((holeEnds f₀).getD f (0, 0)).1 : ℝ) / f₀.Q)
        ((((holeEnds f₁).getD f (0, 0)).1 : ℝ) / f₁.Q))
      (lerp μ ((((holeEnds f₀).getD f (0, 0)).2 : ℝ) / f₀.Q)
        ((((holeEnds f₁).getD f (0, 0)).2 : ℝ) / f₁.Q)) := by
  obtain ⟨hlen₀, hget₀⟩ := holesOK_get h₀
  obtain ⟨hlen₁, hget₁⟩ := holesOK_get h₁
  obtain ⟨hc₀, hl₀, hp₀⟩ := hget₀ f hf
  obtain ⟨hc₁, hl₁, hp₁⟩ := hget₁ f hf
  set ps := holes.getD f []
  have hne : ps ≠ [] := by
    rintro hnil
    rw [hnil] at hc₀
    simp [chainOK] at hc₀
  have hends (fr : Frame) (hlen : holes.length = fr.pieces.length) :
      (holeEnds fr).getD f (0, 0) =
        (((fr.pieces.getD f []).headD (0, 0)).1, ((fr.pieces.getD f []).getLastD (0, 0)).2) := by
    rw [holeEnds, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by omega), Option.map_some, Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  rw [hends f₀ hlen₀, hends f₁ hlen₁]
  obtain ⟨hhead, hlast⟩ := realPieces_ends μ f₀.Q f₁.Q ps (f₀.pieces.getD f [])
    (f₁.pieces.getD f []) hne hl₀.symm hl₁.symm
  rw [← hhead, ← hlast]
  refine forbiddenInterval_of_limitFree hP.le_atTop fun ζ hζ₁ hζ₂ =>
    RealChain.cover (List.ne_nil_of_length_pos ?_) (realPieces_chain hμ₀ hμ₁ hQ₀ hQ₁ _ _ _ hc₀ hc₁)
      ?_ ζ hζ₁ hζ₂
  · rcases ps with _ | ⟨p, ps⟩
    · exact absurd rfl hne
    rcases hpv₀ : f₀.pieces.getD f [] with _ | ⟨u, us⟩
    · rw [hpv₀] at hl₀; simp at hl₀
    rcases hpv₁ : f₁.pieces.getD f [] with _ | ⟨v, vs⟩
    · rw [hpv₁] at hl₁; simp at hl₁
    simp [realPieces]
  · intro t ht ζ' hlo hhi hopen
    obtain ⟨p, u, v, hu, hv, rfl⟩ := mem_realPieces ht
    exact piece_limitFree hP ha ha1 hcaps hB hs hB4 hBs hQ₀ hQ₁ (hp₀ (p, u) hu) (hp₁ (p, v) hv)
      hμ₀ hμ₁ hμa hlo hhi hopen

end Erdos361.Certificates.Row6Mid
