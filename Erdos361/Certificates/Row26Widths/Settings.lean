module

public import Erdos361.Certificates.MovingWidths.Checker
import Mathlib.Data.List.Sublists

/-!
# Row 26's moving width settings

The `MovingWidths` settings for the tripled cores of row 26 cover cutoffs `[133/440, 7/23]`. At an
order `e` with `f = 48e/133 - ⌊(e + 1)/3⌋ + 1 = rateNum e / 133`, the tails of `k • C` start at
`k (s + (2 - f)(1 - 3s)/5)` when `k (2f - 2) ≥ 1`, and otherwise at `k (1 + c)/3`: `c` is
`A_s = (1 - 3s)/5` for minimum scales below `A_s` (`smallSetting`, floor `0`, zero cap `s`) and
`7/250` for minimum scales from `A_s` to `7/250` (`shiftedSetting`, floor `A_s`, zero cap
`s - A_s`). The benchmark is `e R13(s) = e (4s - 1/2)/13`.

`coreOK` covers every pair-free sublist of the eligible labels, `2^15` of them at order 47.
`coreOK_of_chunks` splits the eligible labels as `l₁ ++ l₂` and checks the sublists with each
prefix `y ⊆ l₁` in its own declaration (`chunkOK`).
-/

@[expose] public section

namespace Erdos361.Certificates.Row26Widths

open MovingWidths

/-- The tripled orders of row 26 other than eight. -/
def orders : List ℕ := [13, 16, 17, 18, 19, 23, 24, 26, 29, 32, 36, 38, 41, 47]

/-- `133 f` for the fiber rate `f = 48e/133 - ⌊(e + 1)/3⌋ + 1`. -/
def rateNum (e : ℕ) : ℕ := 48 * e - 133 * ((e + 1) / 3 - 1)

/-- The shortened tail height `k (s + (2 - f)(1 - 3s)/5)` of `k • C`. -/
def shortHeight (e k : ℕ) : Affine :=
  ⟨SQ.ofNQ (NQ.ofFrac (k * (266 - rateNum e)) 665),
    SQ.ofNQ (NQ.ofFrac (k * (3 * rateNum e - 133)) 665)⟩

/-- The tail height of `k • C`: shortened when `k (2f - 2) ≥ 1`, otherwise `wide k`. -/
def height (wide : ℕ → Affine) (e k : ℕ) : Affine :=
  if 133 ≤ 2 * k * (rateNum e - 133) then shortHeight e k else wide k

/-- The benchmark `e (4s - 1/2)/13`. -/
def bench (e : ℕ) : Affine :=
  ⟨SQ.negate (SQ.ofNQ (NQ.ofFrac e 26)), SQ.ofNQ (NQ.ofFrac (4 * e) 13)⟩

/-- The unshortened height `k (1 + A_s)/3 = 2k/5 - k s/5` below `A_s`. -/
def smallWide (k : ℕ) : Affine :=
  ⟨SQ.ofNQ (NQ.ofFrac (2 * k) 5), SQ.negate (SQ.ofNQ (NQ.ofFrac k 5))⟩

/-- The unshortened height `k (1 + 7/250)/3` from `A_s` to `7/250`. -/
def shiftedWide (k : ℕ) : Affine := ⟨SQ.ofNQ (NQ.ofFrac (257 * k) 750), SQ.ofNat 0⟩

/-- Minimum scales below `A_s`: unshortened heights `k (1 + A_s)/3`, floor `0`, zero cap `s`. -/
def smallSetting (e : ℕ) : Setting :=
  ⟨e, [1, 2, 3].map (height smallWide e), ⟨SQ.ofNat 0, SQ.ofNat 0⟩, ⟨SQ.ofNat 0, SQ.ofNat 1⟩,
    bench e⟩

/-- Minimum scales from `A_s` to `7/250`: unshortened heights `k (1 + 7/250)/3`, floor `A_s`,
zero cap `s - A_s`. -/
def shiftedSetting (e : ℕ) : Setting :=
  ⟨e, [1, 2, 3].map (height shiftedWide e),
    ⟨SQ.ofNQ (NQ.ofFrac 1 5), SQ.negate (SQ.ofNQ (NQ.ofFrac 3 5))⟩,
    ⟨SQ.negate (SQ.ofNQ (NQ.ofFrac 1 5)), SQ.ofNQ (NQ.ofFrac 8 5)⟩, bench e⟩

/-- The least cutoff `133/440`. -/
def start : NQ := NQ.ofFrac 133 440

/-- The greatest cutoff `7/23`. -/
def finish : NQ := NQ.ofFrac 7 23

/-- The coverage of `coreOK` for the sublists `y ++ x` with `x` a sublist of `l₂`. -/
def chunkOK (st : Setting) (K : CoreCert) (l₂ y : List ℕ) : Bool :=
  l₂.sublists.all fun x => !pairFree st.order K.target K.support (y ++ x) ||
    K.cases.any fun cs => cs.all fun c => c.covers (y ++ x)

/-- **`coreOK` in chunks.** If the eligible labels are `l₁ ++ l₂`, the cases pass and chain,
and the coverage holds for every prefix `y` in `ys`, the sublists of `l₁`, the core certificate
passes. -/
theorem coreOK_of_chunks {st : Setting} {start finish : NQ} {K : CoreCert} (l₁ l₂ : List ℕ)
    (ys : List (List ℕ)) (hel : eligible st.order K.target K.support = l₁ ++ l₂)
    (hys : l₁.sublists = ys)
    (hcases : (Nat.blt 0 st.order && Nat.ble 2 st.heights.length &&
      K.cases.all fun cs => cs.all (cellOK st K.target K.support) && chainOK start finish cs) = true)
    (hchunk : ∀ y ∈ ys, chunkOK st K l₂ y = true) : coreOK st start finish K = true := by
  simp only [coreOK, Bool.and_eq_true] at hcases ⊢
  refine ⟨hcases, ?_⟩
  rw [hel, List.sublists_append, List.bind_eq_flatMap, List.all_eq_true]
  intro E hE
  simp only [List.mem_filter, List.mem_flatMap, List.mem_map] at hE
  obtain ⟨⟨x, hx, y, hy, rfl⟩, hpair⟩ := hE
  have h := List.all_eq_true.mp (hchunk y (hys ▸ hy)) x hx
  simpa [hpair] using h

/-- A listed certificate of every order passes, so a listed core key has a passing certificate
with zero in its core. -/
theorem exists_cert {setting : ℕ → Setting} {certs : List (ℕ × CoreCert)}
    (hok : certs.all (fun p => coreOK (setting p.1) start finish p.2) = true) {e b : ℕ}
    {C : List ℕ} (hmem : (certs.any fun p => p.1 == e && p.2.target == b && p.2.support == C &&
      p.2.support.contains 0) = true) :
    ∃ K : CoreCert, coreOK (setting e) start finish K = true ∧ K.target = b ∧ K.support = C ∧
      0 ∈ K.support := by
  obtain ⟨p, hp, hpe⟩ := List.any_eq_true.mp hmem
  simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hpe
  obtain ⟨⟨⟨rfl, hb⟩, hC⟩, h0⟩ := hpe
  exact ⟨p.2, List.all_eq_true.mp hok p hp, hb, hC, h0⟩

end Erdos361.Certificates.Row26Widths
