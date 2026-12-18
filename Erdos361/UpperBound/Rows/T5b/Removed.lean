module

public import Erdos361.Certificates.T5bSevenfold.High420
public import Erdos361.UpperBound.Rows.T5b.RemovedTails
import Erdos361.Certificates.Dense.Sound
import Erdos361.UpperBound.Anchors.A15.PureTails
import Erdos361.UpperBound.Anchors.A15.TripledHeights
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Rows.T5b.RemovedCount
import Erdos361.UpperBound.Rows.T6.ProfileMass
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The moving sevenfold gate with removed-fiber tails

A violation of `z(t) ≤ β a` with deficit `|Q| - β e ≤ 1` has a fiber `θ ∈ Q` with the most holes,
and the reduced words `(h - p) Q + p (Q - {θ})` have tails from the removed heights
(`sevenfold_removed_tails`). A checked spec (`Certificates.T5bSevenfold.Spec.closedRemoved`)
closes each rank by a listed search scored per label from ordinary or reduced words for every
choice of `θ` (`removed_exact_profile_le`), by the integrated bound of the reduced words
`(h - ⌊h/2⌋) Q + ⌊h/2⌋ (Q - {θ})`, `2 ≤ h ≤ 7`, with their projected Kneser counts
(`removed_integral_profile_le`), or by the ordinary integrated bound. `sevenfoldGateRemoved` is the
gate, and `sevenfoldHigh420` the instance `β = 37/250` on `[1/25, 33/800]` of the 420 class, with
order 11 left to the caller.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset mem_sumFinset_iff)

namespace Erdos361.T5b

open Shared T6 A15 Certificates Certificates.A15Powers Certificates.T5bSevenfold
  Certificates.T6TripledWidths

private theorem sumFinset_constant {d : ℕ} (Q : Finset (ZMod d)) (k : ℕ) :
    sumFinset (fun _ : Fin k => Q) = k • Q := by
  induction k with
  | zero => rfl
  | succ k hk =>
    change sumFinset (fun _ : Fin k => Q) + Q = (k + 1) • Q
    rw [hk, add_nsmul, one_nsmul]

private theorem rotateBits_sound {e r bits b : ℕ} (hr : r < e)
    (hb : (rotateBits e r bits).testBit b = true) :
    ∃ x, bits.testBit x = true ∧ (x + r) % e = b := by
  simp only [rotateBits, Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hb
  rcases hb.2 with ⟨hbr, h⟩ | h
  · exact ⟨b - r, h, by rw [Nat.sub_add_cancel hbr, Nat.mod_eq_of_lt hb.1]⟩
  · exact ⟨e - r + b, h, by
      rw [show e - r + b + r = e + b by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hb.1]⟩

private theorem shiftUnion_sound {e bits b : ℕ} {xs : List ℕ} (hxs : ∀ r ∈ xs, r < e)
    (hb : (shiftUnion e bits xs).testBit b = true) :
    ∃ r ∈ xs, ∃ x, bits.testBit x = true ∧ (x + r) % e = b := by
  induction xs with
  | nil => simp [shiftUnion] at hb
  | cons r xs ih =>
    change (rotateBits e r bits ||| shiftUnion e bits xs).testBit b = true at hb
    rw [Nat.testBit_or, Bool.or_eq_true] at hb
    rcases hb with h | h
    · exact ⟨r, by simp, rotateBits_sound (hxs r (by simp)) h⟩
    · obtain ⟨q, hq, x, hx, hsum⟩ := ih (fun q hq => hxs q (List.mem_cons_of_mem _ hq)) h
      exact ⟨q, List.mem_cons_of_mem _ hq, x, hx, hsum⟩

private theorem powerMask_sound {e b : ℕ} {xs : List ℕ} (hxs : ∀ r ∈ xs, r < e) (k : ℕ)
    (h : (powerMask e xs k).testBit b = true) : b ∈ power e xs k := by
  induction k generalizing b with
  | zero =>
    change (2 ^ 0).testBit b = true at h
    rw [Nat.testBit_two_pow] at h
    exact List.mem_singleton.mpr (of_decide_eq_true h).symm
  | succ k ih =>
    obtain ⟨r, hr, x, hx, hsum⟩ := shiftUnion_sound hxs h
    simp only [power, List.mem_eraseDups, List.mem_flatMap, List.mem_map]
    exact ⟨x, ih hx, r, hr, hsum⟩

/-- A search passes for any leaf that its own leaf implies on supports below the order. -/
private theorem tripleSearch_mono {d b : ℕ} {leaf leaf' : List ℕ → Bool}
    (himp : ∀ xs, (∀ z ∈ xs, z < d) → leaf xs = true → leaf' xs = true) :
    ∀ (left next : ℕ) (xs : List ℕ) (bits : ℕ), (∀ z ∈ xs, z < d) →
      tripleSearch d b leaf left next xs bits = true →
      tripleSearch d b leaf' left next xs bits = true
  | 0, _, xs, _, hxs, h => himp xs hxs h
  | left + 1, next, xs, bits, hxs, h => by
    simp only [tripleSearch, List.all_eq_true, Bool.or_eq_true] at h ⊢
    intro r hr
    rcases h r hr with h | h
    · exact Or.inl h
    · refine Or.inr (tripleSearch_mono himp left (r + 1) (r :: xs) _ (fun z hz => ?_) h)
      have hr' := List.mem_range'_1.mp hr
      rcases List.mem_cons.mp hz with rfl | hz
      · omega
      · exact hxs z hz

/-- The masked search lists every support that the list search lists. -/
private theorem sevenSearch_of_mask {e b j : ℕ} {cores : List (List ℕ)} (he : 0 < e)
    (h : sevenSearchMask e b j cores = true) : sevenSearch e b j cores = true := by
  refine tripleSearch_mono (fun xs hxs hleaf => ?_) _ _ _ _ (by simp) h
  simp only [sevenLeafMask, sevenLeaf, Bool.or_eq_true] at hleaf ⊢
  rcases hleaf with hbit | hlisted
  · refine Or.inl (List.contains_iff_mem.mpr (powerMask_sound (fun r hr => ?_) 7 hbit))
    rcases List.mem_cons.mp hr with rfl | hr
    · exact he
    · exact hxs r hr
  · exact Or.inr hlisted

/-- The target of a violation is a nonzero residue divisible by `gcd(e, modulus)`. -/
private theorem target_facts {U : Ultrafilter ℕ} {D e : ℕ} [NeZero e] {b : ZMod e}
    {Q : Finset (ZMod e)} (hQ₀ : 0 ∈ Q) (hmiss : b ∉ sumFinset (fun _ : Fin 7 => Q))
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (hclass : ∀ᶠ n : ℕ in U, D ∣ n) :
    b ≠ 0 ∧ Nat.gcd e D ∣ b.val := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    exact hmiss ((mem_sumFinset_iff _ _).mpr ⟨fun _ => 0, fun _ => hQ₀, by simp⟩)
  · obtain ⟨n, hn, hcl⟩ := (hb.and hclass).exists
    rw [← hn, ZMod.val_natCast]
    exact (Nat.dvd_mod_iff (Nat.gcd_dvd_left e D)).mpr ((Nat.gcd_dvd_right e D).trans hcl)

/-- A unit image of a support whose sevenfold sums omit `b` omits the image of `b`. -/
private theorem unit_image_misses {e : ℕ} {v : ZMod e} (hv : IsUnit v) {b : ZMod e}
    {Q : Finset (ZMod e)} (hmiss : b ∉ sumFinset (fun _ : Fin 7 => Q)) :
    v * b ∉ sumFinset (fun _ : Fin 7 => Q.image (v * ·)) := by
  intro hm
  obtain ⟨g, hg, hsum⟩ := (mem_sumFinset_iff _ _).mp hm
  choose q hq hqg using fun i => Finset.mem_image.mp (hg i)
  apply hmiss
  refine (mem_sumFinset_iff _ _).mpr ⟨q, hq, hv.mul_left_cancel ?_⟩
  rw [Finset.mul_sum, ← hsum]
  exact Finset.sum_congr rfl fun i _ => hqg i

private theorem rComplement_add {e b : ℕ} (hb : b < e) (m r : ℕ) :
    (m : ZMod e) * (r : ZMod e) + (rComplement e b m r : ZMod e) = (b : ZMod e) := by
  have hd : 0 < e := by omega
  have hsub : m * r % e ≤ e + b := by
    have := Nat.mod_lt (m * r) hd
    omega
  rw [rComplement]
  change (m : ZMod e) * (r : ZMod e) + (((e + b - (m * r) % e) % e : ℕ) : ZMod e) = _
  rw [ZMod.natCast_mod, Nat.cast_sub hsub, Nat.cast_add, ZMod.natCast_self,
    zero_add, ZMod.natCast_mod, Nat.cast_mul]
  abel

private theorem tail_at_target_ge_one {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a H : ℝ} {d u : ℕ} {b : ZMod d} (hP : StandingProfile U S P a)
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod d) * (n : ZMod d) = b)
    (h : ProfileTail U S (u : ZMod d) b H) : 1 ≤ H := by
  by_contra! hlt
  have he : 0 < (1 - H) / 2 := by linarith
  obtain ⟨n, htail, ht, hn⟩ := ((h _ he).and (hb.and hP.omits)).exists
  apply hn (htail n ht _)
  calc
    (H + (1 - H) / 2) * (n : ℝ) ≤ 1 * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
    _ = n := one_mul _

/-- **A checked witness bounds the width of its label**, given the tails of the ordinary and
reduced words in the normalized labels. -/
private theorem rChoice_width_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} {G : Spec} {e j t u : ℕ} {E : Finset ℕ} {core : List ℕ} {thin r : ℕ} {c : RChoice}
    (D : DenseMassData U S P a G.cutoff.val e u E) (hP : StandingProfile U S P a)
    (hu : IsUnit (u : ZMod e)) (ha₀ : G.low.val ≤ a) (hlow : (G.low.val : ℝ) ≤ G.cutoff.val)
    (ht₀ : 0 < t) (ht : t < e) (htarget : ∀ᶠ n : ℕ in U, (u : ZMod e) * (n : ZMod e) = t)
    (hrows : ∀ h p, 2 ≤ h → (p = 0 → G.ordinary e j = true) → (p ≠ 0 → 2 * p ≤ h ∧ thin ∈ core) →
      ∀ i ∈ rWord e core thin h p,
        ProfileTail U S (u : ZMod e) (i : ZMod e) (G.wordHeight e j h p).val)
    (hr : r < e) (hok : G.rChoiceOK e t j core thin r c = true) :
    (if r = 0 ∨ r ∈ E then D.mass r else 0) ≤ ((G.rWidth e j c).val : ℝ) := by
  have he : 0 < e := by omega
  have hC : (0 : ℝ) ≤ G.cutoff.val := by exact_mod_cast NQ.val_nonneg _
  have hA : (0 : ℝ) ≤ G.low.val := by exact_mod_cast NQ.val_nonneg _
  let f : ℝ := (G.rFloor e j c).val
  simp only [Spec.rChoiceOK, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq,
    List.contains_iff_mem] at hok
  obtain ⟨hfl, hcap⟩ := hok
  -- The floor: the least scale, or a tail at the complement of `m` copies of the label.
  have hfloor : f = G.low.val ∨ ∃ H : ℝ, 0 ≤ H ∧ 0 < c.m ∧ f = max (1 - H) 0 / c.m ∧
      ProfileTail U S (u : ZMod e) (rComplement e t c.m r : ZMod e) H := by
    rcases hfl with hh | ⟨⟨⟨⟨⟨hh, -⟩, hm⟩, -⟩, hp⟩, hmem⟩
    · left
      simp [f, Spec.rFloor, hh]
    · right
      have hh₀ : Nat.beq c.h 0 = false := Bool.eq_false_iff.mpr fun h => by
        have := Nat.eq_of_beq_eq_true h
        omega
      have hcond (hp₀ : c.p ≠ 0) : 2 * c.p ≤ c.h ∧ thin ∈ core := by
        have hbeq : Nat.beq c.p 0 = false :=
          Bool.eq_false_iff.mpr fun h => hp₀ (Nat.eq_of_beq_eq_true h)
        rw [hbeq, Bool.cond_false, Bool.and_eq_true, Nat.ble_eq, List.contains_iff_mem] at hp
        exact hp
      have hord (hp₀ : c.p = 0) : G.ordinary e j = true := by
        rw [hp₀] at hp
        exact hp
      refine ⟨_, by exact_mod_cast NQ.val_nonneg _, hm, ?_,
        hrows c.h c.p hh hord hcond _ hmem⟩
      simp [f, Spec.rFloor, hh₀, NQ.val_divNat, NQ.val_tsub, NQ.val_ofNat, Rat.cast_max]
  have hfloorE (hrE : r ∈ E) : f ≤ D.height r := by
    rcases hfloor with hf | ⟨H, hH, hm, hf, htail⟩
    · rw [hf]
      exact ha₀.trans (first_height_ge_minimum D hP hrE)
    · have hfirst := first_word_ge_of_tail D hP hu hH htail htarget (fun _ : Fin c.m => r)
        (fun _ => hrE) (by simpa [Finset.sum_const, nsmul_eq_mul] using rComplement_add ht c.m r)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hfirst
      rw [hf]
      exact (div_le_iff₀ (by exact_mod_cast hm : (0 : ℝ) < c.m)).mpr
        (max_le (by simpa only [mul_comm] using hfirst)
          (mul_nonneg (D.height_mem r hrE).1 (Nat.cast_nonneg c.m)))
  have hfloor₀ (hr₀ : r = 0) : f ≤ min a (G.cutoff.val : ℝ) := by
    subst hr₀
    rcases hfloor with hf | ⟨H, hH, hm, hf, htail⟩
    · rw [hf]
      exact le_min ha₀ hlow
    · have htarget' := rComplement_add ht c.m 0
      rw [Nat.cast_zero, mul_zero, zero_add] at htarget'
      rw [htarget'] at htail
      have hone := tail_at_target_ge_one hP htarget htail
      rw [hf, max_eq_right (sub_nonpos.mpr hone), zero_div]
      exact le_min (hA.trans ha₀) hC
  rcases hcap with hk | ⟨⟨hk, -⟩, hmod⟩
  · have hval : ((G.rWidth e j c).val : ℝ) = max ((G.cutoff.val : ℝ) - f) 0 := by
      simp [f, Spec.rWidth, hk, NQ.val_tsub, Rat.cast_max]
    rw [hval]
    by_cases hr₀ : r = 0
    · subst r
      simp only [true_or, ite_true]
      exact le_max_of_le_left (D.zero_mass.trans (sub_le_sub_left (hfloor₀ rfl) _))
    by_cases hrE : r ∈ E
    · simp only [hrE, or_true, ite_true]
      exact le_max_of_le_left ((D.packing r hrE).trans (sub_le_sub_left (hfloorE hrE) _))
    · simp only [hr₀, hrE, or_self, ite_false]
      exact le_max_right _ _
  · have hk₀ : 0 < c.k := by omega
    have hval : ((G.rWidth e j c).val : ℝ) =
        max (max ((G.cutoff.val : ℝ) - 1 / c.k) 0) (max (1 / c.k - f) 0) := by
      have hbeq : Nat.beq c.k 0 = false := Bool.eq_false_iff.mpr fun h => by
        have := Nat.eq_of_beq_eq_true h
        omega
      simp [f, Spec.rWidth, hbeq, NQ.val_max, NQ.val_tsub, NQ.val_ofFrac _ hk₀, Rat.cast_max]
    rw [hval]
    have hmod' : c.k * r % e = t := hmod
    have hr₀ : r ≠ 0 := by
      rintro rfl
      rw [mul_zero, Nat.zero_mod] at hmod'
      omega
    by_cases hrE : r ∈ E
    · simp only [hrE, or_true, ite_true]
      have hres : (c.k : ZMod e) * (r : ZMod e) = (t : ZMod e) := by
        rw [← Nat.cast_mul, ← ZMod.natCast_mod, hmod']
      have hsym := width_le_symmetric D hP hC he hk hu htarget hrE (hfloorE hrE) hres
      exact hsym.trans (max_le_max (le_max_left _ _) (le_max_left _ _))
    · simp only [hr₀, hrE, or_self, ite_false]
      exact (le_max_right _ _).trans (le_max_left _ _)

/-- A list of bounds on paired entries bounds the sum of the first entries. -/
private theorem sum_map_le_rWidthSum (G : Spec) (e j : ℕ) (w : ℕ → ℝ) :
    ∀ (rs : List ℕ) (cs : List RChoice), rs.length = cs.length →
      (∀ p ∈ rs.zip cs, w p.1 ≤ (G.rWidth e j p.2).val) →
      (rs.map w).sum ≤ (G.rWidthSum e j cs).val
  | [], [], _, _ => by simp [Spec.rWidthSum, NQ.val_ofNat]
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | r :: rs, c :: cs, h, hb => by
    have hc := hb (r, c) (by simp)
    have hcs := sum_map_le_rWidthSum G e j w rs cs (by simpa using h)
      (fun p hp => hb p (by simp [hp]))
    simpa [Spec.rWidthSum, NQ.val_add, Rat.cast_add] using add_le_add hc hcs

/-- **An enumerated rank with removed-fiber tails.** If the search of every normalized target
passes and each listed support is scored for every choice of the removed label, the profile at
the cutoff is at most the benchmark. -/
theorem removed_exact_profile_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} {G : Spec} {cases : List RCase} {e : ℕ} (hP : StandingProfile U S P a) (he : 0 < e)
    {b : ZMod e} {Q : Finset (ZMod e)} {θ : ZMod e} (hθ : θ ∈ Q) (hQ₀ : 0 ∈ Q)
    (hmiss : b ∉ sumFinset (fun _ : Fin 7 => Q)) (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (hclass : ∀ᶠ n : ℕ in U, G.modulus ∣ n) (hok : G.removedExactOK cases e Q.card = true)
    (htails : G.ordinary e Q.card = true → SevenTails U S G e Q)
    (hremoved : RemovedTails U S G e Q θ) (ha₀ : G.low.val ≤ a)
    (hlow : (G.low.val : ℝ) ≤ G.cutoff.val) :
    P G.cutoff.val ≤ G.bench.val := by
  have : NeZero e := ⟨he.ne'⟩
  simp only [Spec.removedExactOK, Bool.and_eq_true, List.all_eq_true] at hok
  obtain ⟨⟨-, hnorm⟩, hsearch⟩ := hok
  obtain ⟨hb₀, hdvd⟩ := target_facts hQ₀ hmiss hb hclass
  -- Normalize the target.
  have hv := List.all_eq_true.mp hnorm b.val (List.mem_range.mpr (ZMod.val_lt b))
  have hpos : b.val ≠ 0 := (ZMod.val_ne_zero b).mpr hb₀
  have hmod : b.val % Nat.gcd e G.modulus = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hbeq₁ : Nat.beq b.val 0 = false :=
    Bool.eq_false_iff.mpr fun h => hpos (Nat.eq_of_beq_eq_true h)
  have hbeq₂ : Nat.beq (b.val % Nat.gcd e G.modulus) 0 = true := by rw [hmod]; rfl
  simp only [hbeq₁, hbeq₂, Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true,
    List.contains_iff_mem] at hv
  obtain ⟨u, -, hu, ht⟩ := hv
  let t := u * b.val % e
  have hunit : IsUnit (u : ZMod e) := (ZMod.isUnit_iff_coprime u e).mpr (Nat.eq_of_beq_eq_true hu)
  have hut : (u : ZMod e) * b = t := by
    rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val]
  obtain ⟨-, htpos⟩ : t < e ∧ 0 < t := by
    simp only [Spec.targets, List.mem_filter, List.mem_range, Bool.and_eq_true, Nat.blt_eq] at ht
    exact ⟨ht.1, ht.2.1.1⟩
  have htlt : t < e := Nat.mod_lt _ he
  let f : ZMod e → ZMod e := ((u : ZMod e) * ·)
  have hinj : Function.Injective f := fun y z h => hunit.mul_left_cancel h
  let Q' := Q.image f
  have hcard : Q'.card = Q.card := Finset.card_image_of_injective _ hinj
  have hmiss' : (t : ZMod e) ∉ sumFinset (fun _ : Fin 7 => Q') :=
    hut ▸ unit_image_misses hunit hmiss
  -- The listed support and the group of its removed label.
  have ht' := hsearch t ht
  obtain ⟨c, hc, hcQ⟩ := seven_listed (sevenSearch_of_mask he ht'.1) htlt hcard
    (Finset.mem_image.mpr ⟨0, hQ₀, mul_zero _⟩) hmiss'
  obtain ⟨case, hcase, rfl⟩ := List.mem_map.mp hc
  obtain ⟨hlt, hgroups⟩ := ht'.2 case hcase
  have hlift (i : ℕ) (hi : i ∈ case.2.2.1) : ∃ y ∈ Q, (u : ZMod e) * y = i := by
    have hi' : (i : ZMod e) ∈ Q' :=
      hcQ ▸ Finset.mem_image.mpr ⟨i, List.mem_toFinset.mpr hi, rfl⟩
    obtain ⟨y, hy, hfy⟩ := Finset.mem_image.mp hi'
    exact ⟨y, hy, hfy⟩
  have hval (i : ℕ) (hi : i ∈ case.2.2.1) {y : ZMod e} (hy : (u : ZMod e) * y = i) :
      ((u : ZMod e) * y).val = i := by
    have hie : i < e := by simpa using hlt i hi
    rw [hy, ZMod.val_natCast, Nat.mod_eq_of_lt hie]
  have hθ' : ((u : ZMod e) * θ).val ∈ case.2.2.1 := by
    have hm : (u : ZMod e) * θ ∈ Q' := Finset.mem_image.mpr ⟨θ, hθ, rfl⟩
    rw [← hcQ] at hm
    obtain ⟨i, hi, hiθ⟩ := Finset.mem_image.mp hm
    have hi' := List.mem_toFinset.mp hi
    rw [hval i hi' hiθ.symm]
    exact hi'
  obtain ⟨g, -, hgok⟩ := List.any_eq_true.mp (hgroups _ hθ')
  rw [Bool.and_eq_true, Bool.or_eq_true] at hgok
  obtain ⟨hgθ, hscore⟩ := hgok
  have hthin (hin : g.1 ∈ case.2.2.1) : g.1 = ((u : ZMod e) * θ).val := by
    rcases hgθ with h | h
    · exact Nat.eq_of_beq_eq_true h
    · exact absurd hin (by simpa using h)
  have hlift' (hin : g.1 ∈ case.2.2.1) (i : ℕ)
      (hi : i ∈ case.2.2.1.filter fun y => !Nat.beq y g.1) :
      ∃ y ∈ Q.erase θ, (u : ZMod e) * y = i := by
    obtain ⟨hi, hne⟩ := List.mem_filter.mp hi
    obtain ⟨y, hy, hyi⟩ := hlift i hi
    refine ⟨y, Finset.mem_erase.mpr ⟨?_, hy⟩, hyi⟩
    rintro rfl
    rw [hthin hin, hval i hi hyi] at hne
    simp at hne
  -- The tails of the ordinary and reduced words in the normalized labels.
  have hrows (h p : ℕ) (hh : 2 ≤ h) (hord : p = 0 → G.ordinary e Q.card = true)
      (hp : p ≠ 0 → 2 * p ≤ h ∧ g.1 ∈ case.2.2.1) (i : ℕ) (hi : i ∈ rWord e case.2.2.1 g.1 h p) :
      ProfileTail U S (u : ZMod e) (i : ZMod e) (G.wordHeight e Q.card h p).val := by
    rcases Nat.eq_zero_or_pos p with rfl | hp₀
    · have hi' : i ∈ power e case.2.2.1 h := hi
      obtain ⟨y, hy, hy'⟩ := power_list_lifts hlift h i hi'
      exact ProfileTail.transport (htails (hord rfl) h hh y hy) le_rfl fun z hz =>
        (one_mul z).trans (hunit.mul_left_cancel (hz.trans hy'.symm))
    · obtain ⟨hph, hin⟩ := hp hp₀.ne'
      have hbeq : Nat.beq p 0 = false :=
        Bool.eq_false_iff.mpr fun h => hp₀.ne' (Nat.eq_of_beq_eq_true h)
      simp only [rWord, hbeq, Bool.cond_false, List.mem_flatMap, List.mem_map] at hi
      obtain ⟨x, hx, y, hy, rfl⟩ := hi
      obtain ⟨y₁, hy₁, hy₁'⟩ := power_list_lifts hlift (h - p) x hx
      obtain ⟨y₂, hy₂, hy₂'⟩ := power_list_lifts (hlift' hin) p y hy
      have htail := hremoved h p hp₀ hph (y₁ + y₂) (Finset.mem_add.mpr ⟨y₁, hy₁, y₂, hy₂, rfl⟩)
      have hheight : G.wordHeight e Q.card h p = G.removedHeight e Q.card h p := by
        simp only [Spec.wordHeight, hbeq, Bool.cond_false]
      have hxy : (((x + y) % e : ℕ) : ZMod e) = (u : ZMod e) * (y₁ + y₂) := by
        rw [ZMod.natCast_mod, Nat.cast_add, mul_add, hy₁', hy₂']
      rw [hheight]
      exact ProfileTail.transport htail le_rfl fun z hz =>
        (one_mul z).trans (hunit.mul_left_cancel (hz.trans hxy))
  -- The widths at the cutoff and their sum.
  have hC : (0 : ℝ) ≤ G.cutoff.val := by exact_mod_cast NQ.val_nonneg _
  obtain ⟨E, hE, ⟨D⟩⟩ := exists_massData hP hC he hunit
  have htarget : ∀ᶠ n : ℕ in U, (u : ZMod e) * (n : ZMod e) = t :=
    hb.mono fun n hn => by rw [hn, hut]
  let w (i : ℕ) := if i = 0 ∨ i ∈ E then D.mass i else 0
  simp only [Spec.rScoreOK, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, NQ.le_iff] at hscore
  have hlength : (List.range e).length = g.2.length := by
    simpa only [List.length_range] using hscore.1.1.symm
  have hbound := (sum_map_le_rWidthSum G e Q.card w _ g.2 hlength fun p hp =>
    rChoice_width_le D hP hunit ha₀ hlow htpos htlt htarget hrows
      (List.mem_range.mp (List.of_mem_zip hp).1) (hscore.1.2 p hp)).trans
    (show ((G.rWidthSum e Q.card g.2).val : ℝ) ≤ (NQ.mul G.bench (NQ.ofNat e)).val by
      exact_mod_cast hscore.2)
  have hsub : insert 0 E ⊆ Finset.range e := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact Finset.mem_range.mpr he
    · exact Finset.mem_range.mpr (Finset.mem_Ioo.mp (hE hi)).2
  have hsum : ((List.range e).map w).sum = (e : ℝ) * P G.cutoff.val := by
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    calc
      _ = ∑ i ∈ insert 0 E, w i := (Finset.sum_subset hsub fun i _ hi =>
        ite_eq_right (fun h => hi (Finset.mem_insert.mpr h))).symm
      _ = ∑ i ∈ insert 0 E, D.mass i := Finset.sum_congr rfl fun i hi =>
        ite_eq_left (Finset.mem_insert.mp hi)
      _ = _ := D.total.symm
  rw [hsum, NQ.val_mul, NQ.val_ofNat] at hbound
  push_cast at hbound
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  nlinarith only [hbound, heR]

/-- The credit of a label from the reduced tails `h, ..., h + n - 1` at the running level `L`,
given the union `V` of the earlier reduced words: each gap of the running minima of the levels
while the label is in the union, and the last level down to the least scale. -/
private noncomputable def unionLoad (G : Spec) (e j : ℕ) (B : ℕ → Finset ℕ) (i : ℕ) :
    ℕ → ℕ → NQ → Finset ℕ → ℝ
  | _, 0, L, V => if i ∈ V then (L.val : ℝ) - G.low.val else 0
  | h, n + 1, L, V =>
    (if i ∈ V then (L.val : ℝ) - (NQ.min L (G.removedLevel e j h)).val else 0) +
      unionLoad G e j B i (h + 1) n (NQ.min L (G.removedLevel e j h)) (V ∪ B h)

private theorem unionLoad_mem {G : Spec} {e j : ℕ} {B : ℕ → Finset ℕ} {i : ℕ} :
    ∀ n h L V, i ∈ V → unionLoad G e j B i h n L V = (L.val : ℝ) - G.low.val
  | 0, h, L, V, hi => by simp [unionLoad, hi]
  | n + 1, h, L, V, hi => by
    rw [unionLoad, ite_eq_left hi, unionLoad_mem n (h + 1) _ _ (Finset.mem_union_left _ hi)]
    ring

/-- A label's width and credit fit below `cutoff - low`: once the label joins the union at a
tail, its width is at most `cutoff` minus that tail's level, which bounds the running level. -/
private theorem unionLoad_label {G : Spec} {e j : ℕ} {B : ℕ → Finset ℕ} {i : ℕ} {w : ℝ}
    (hbase : w ≤ G.cutoff.val - G.low.val)
    (hlev : ∀ h, 2 ≤ h → h ≤ 7 → i ∈ B h → w ≤ G.cutoff.val - (G.removedLevel e j h).val) :
    ∀ n h L V, 2 ≤ h → h + n ≤ 8 → (i ∈ V → w ≤ G.cutoff.val - L.val) →
      w + unionLoad G e j B i h n L V ≤ G.cutoff.val - G.low.val
  | 0, h, L, V, _, _, hV => by
    by_cases hi : i ∈ V
    · rw [unionLoad_mem 0 h L V hi]
      linarith [hV hi]
    · simp only [unionLoad, ite_eq_right hi, add_zero]
      exact hbase
  | n + 1, h, L, V, hh, hn, hV => by
    by_cases hi : i ∈ V
    · rw [unionLoad_mem (n + 1) h L V hi]
      linarith [hV hi]
    rw [unionLoad, ite_eq_right hi, zero_add]
    refine unionLoad_label hbase hlev n (h + 1) _ _ (by omega) (by omega) fun hi' => ?_
    have hiB : i ∈ B h := (Finset.mem_union.mp hi').resolve_left hi
    have hmin : ((NQ.min L (G.removedLevel e j h)).val : ℝ) ≤ (G.removedLevel e j h).val := by
      rw [NQ.val_min, Rat.cast_min]
      exact min_le_right _ _
    linarith [hlev h hh (by omega) hiB]

/-- The union credits are at most the summed credits of the labels, when each reduced word has
at least its projected Kneser count of labels. -/
private theorem unionCredits_le {G : Spec} {e j : ℕ} {B : ℕ → Finset ℕ}
    (hlow : (G.low.val : ℝ) ≤ G.cutoff.val)
    (hB : ∀ h, 2 ≤ h → h ≤ 7 → deletedCount e j h ≤ (B h).card ∧ B h ⊆ Finset.range e) :
    ∀ n h L c V, 2 ≤ h → h + n ≤ 8 → (G.low.val : ℝ) ≤ L.val → c ≤ V.card →
      V ⊆ Finset.range e →
      ((G.unionCredits e j h n L c).val : ℝ) ≤ ∑ i ∈ Finset.range e, unionLoad G e j B i h n L V
  | 0, h, L, c, V, _, _, hL, hc, hV => by
    have hsum : ∑ i ∈ Finset.range e, unionLoad G e j B i h 0 L V =
        V.card * ((L.val : ℝ) - G.low.val) := by
      simp only [unionLoad]
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hV, Finset.sum_const, nsmul_eq_mul]
    rw [hsum]
    simp only [Spec.unionCredits, NQ.val_mul, NQ.val_tsub, NQ.val_ofNat]
    push_cast
    rw [max_eq_left (sub_nonneg.mpr hL)]
    have hcV : (c : ℝ) ≤ V.card := by exact_mod_cast hc
    nlinarith only [mul_le_mul_of_nonneg_left hcV (sub_nonneg.mpr hL)]
  | n + 1, h, L, c, V, hh, hn, hL, hc, hV => by
    set L' := NQ.min L (G.removedLevel e j h) with hL'
    have hgap : (0 : ℝ) ≤ L.val - L'.val := by
      rw [hL', NQ.val_min, Rat.cast_min]
      linarith only [min_le_left (L.val : ℝ) (G.removedLevel e j h).val]
    have hlev : (G.low.val : ℝ) ≤ (G.removedLevel e j h).val := by
      simp only [Spec.removedLevel, NQ.val_min, NQ.val_max, Rat.cast_min, Rat.cast_max]
      exact le_min hlow (le_max_left _ _)
    have hLow' : (G.low.val : ℝ) ≤ L'.val := by
      rw [hL', NQ.val_min, Rat.cast_min]
      exact le_min hL hlev
    obtain ⟨hcount, hBsub⟩ := hB h hh (by omega)
    have hc' : Nat.max c (deletedCount e j h) ≤ (V ∪ B h).card :=
      Nat.max_le.mpr ⟨hc.trans (Finset.card_le_card Finset.subset_union_left),
        hcount.trans (Finset.card_le_card Finset.subset_union_right)⟩
    have ih := unionCredits_le hlow hB n (h + 1) L' _ _ (by omega) (by omega) hLow' hc'
      (Finset.union_subset hV hBsub)
    have hsum : ∑ i ∈ Finset.range e, unionLoad G e j B i h (n + 1) L V =
        V.card * ((L.val : ℝ) - L'.val) +
          ∑ i ∈ Finset.range e, unionLoad G e j B i (h + 1) n L' (V ∪ B h) := by
      simp only [unionLoad, Finset.sum_add_distrib]
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hV, Finset.sum_const, nsmul_eq_mul]
    rw [hsum]
    simp only [Spec.unionCredits, NQ.val_add, NQ.val_mul, NQ.val_tsub, NQ.val_ofNat]
    push_cast
    rw [max_eq_left hgap]
    have hcV : (c : ℝ) ≤ V.card := by exact_mod_cast hc
    nlinarith only [mul_le_mul_of_nonneg_left hcV hgap, ih]

/-- **An integrated rank with removed-fiber tails.** With deficit at most one, the reduced tails
`(h - ⌊h/2⌋) Q + ⌊h/2⌋ (Q - {θ})`, `2 ≤ h ≤ 7`, and their projected Kneser counts bound the
profile at the cutoff by the benchmark. -/
theorem removed_integral_profile_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} {G : Spec} {e : ℕ} (hP : StandingProfile U S P a) (he : 0 < e) {b : ZMod e}
    {Q : Finset (ZMod e)} {θ : ZMod e} (hθ : θ ∈ Q) (hQ₀ : 0 ∈ Q)
    (hmiss : b ∉ sumFinset (fun _ : Fin 7 => Q))
    (haper : Aperiodic (sumFinset (fun _ : Fin 7 => Q))) (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (hok : G.removedIntegralOK e Q.card = true) (htails : RemovedTails U S G e Q θ)
    (ha₀ : G.low.val ≤ a) (hlow : (G.low.val : ℝ) ≤ G.cutoff.val) :
    P G.cutoff.val ≤ G.bench.val := by
  classical
  have : NeZero e := ⟨he.ne'⟩
  simp only [Spec.removedIntegralOK, Bool.and_eq_true, Nat.ble_eq] at hok
  obtain ⟨⟨-, hj⟩, hval⟩ := hok
  let A : ℝ := G.low.val
  let C : ℝ := G.cutoff.val
  let H (h : ℕ) : ℝ := (G.removedHeight e Q.card h (h / 2)).val
  let W (h : ℕ) := sumFinset (fun _ : Fin (h - h / 2) => Q) +
    sumFinset (fun _ : Fin (h / 2) => Q.erase θ)
  let B (h : ℕ) := (W h).image (fun r => (b - r).val)
  have hA : 0 ≤ A := by dsimp only [A]; exact_mod_cast NQ.val_nonneg G.low
  have hAC : A ≤ C := hlow
  have hC : 0 ≤ C := hA.trans hAC
  have hBsub (h : ℕ) : B h ⊆ Finset.range e := by
    intro r hr
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_range.mpr (ZMod.val_lt _)
  have hBcard (h : ℕ) : (B h).card = (W h).card := by
    apply Finset.card_image_of_injective
    intro v u h
    apply sub_right_injective
    simpa only [ZMod.natCast_zmod_val] using congrArg (Nat.cast : ℕ → ZMod e) h
  have hWseven (h : ℕ) (hh' : h ≤ 7) : W h ⊆ sumFinset (fun _ : Fin 7 => Q) := by
    dsimp only [W]
    rw [sumFinset_constant, sumFinset_constant, sumFinset_constant]
    calc (h - h / 2) • Q + (h / 2) • Q.erase θ ⊆ (h - h / 2) • Q + (h / 2) • Q :=
          Finset.add_subset_add_left (Finset.nsmul_subset_nsmul_left (Finset.erase_subset θ Q))
      _ = h • Q := by rw [← add_nsmul, Nat.sub_add_cancel (Nat.div_le_self h 2)]
      _ ⊆ 7 • Q := Finset.nsmul_subset_nsmul le_rfl hQ₀ hh'
  have hBcount (h : ℕ) (hh : 2 ≤ h) (hh' : h ≤ 7) : deletedCount e Q.card h ≤ (B h).card := by
    rw [hBcard]
    exact deleted_card hθ hQ₀ hj hmiss haper hh hh'
  -- The widths at the cutoff.
  obtain ⟨E, hE, ⟨D⟩⟩ := exists_massData (u := 1) hP hC he
    (by simpa only [Nat.cast_one] using (isUnit_one : IsUnit (1 : ZMod e)))
  let w (i : ℕ) := if i = 0 ∨ i ∈ E then D.mass i else 0
  have hw₀ (i : ℕ) : 0 ≤ w i := by
    dsimp only [w]
    split_ifs
    · exact D.mass_nonneg i
    · exact le_rfl
  have hbase (i : ℕ) : w i ≤ C - A := by
    by_cases hi : i = 0
    · subst i
      simpa [w] using D.zero_mass.trans (sub_le_sub_left (le_min ha₀ hAC) C)
    · by_cases hi' : i ∈ E
      · simp only [w, ite_eq_left (Or.inr hi')]
        exact (D.packing i hi').trans
          (sub_le_sub_left (ha₀.trans (first_height_ge_minimum D hP hi')) C)
      · simp only [w, ite_eq_right (not_or_intro hi hi')]
        exact sub_nonneg.mpr hAC
  have htailWidth (h : ℕ) (hh : 2 ≤ h) (hh' : h ≤ 7) {i : ℕ} (hi : i ∈ B h) :
      w i ≤ max (C - (1 - H h)) 0 := by
    have hi₀ : i ≠ 0 := by
      rintro rfl
      obtain ⟨v, hv, hval⟩ := Finset.mem_image.mp hi
      have heq : b - v = 0 := by
        simpa only [ZMod.natCast_zmod_val, Nat.cast_zero] using
          congrArg (Nat.cast : ℕ → ZMod e) hval
      exact hmiss ((sub_eq_zero.mp heq).symm ▸ hWseven h hh' hv)
    by_cases hi' : i ∈ E
    · obtain ⟨v, hv, hval⟩ := Finset.mem_image.mp hi
      have heq : (i : ZMod e) = b - v := by
        simpa only [ZMod.natCast_zmod_val] using (congrArg (Nat.cast : ℕ → ZMod e) hval).symm
      have hres : (∑ _ : Fin 1, (i : ZMod e)) + v = b := by simp [heq]
      have hH : (0 : ℝ) ≤ H h := by dsimp only [H]; exact_mod_cast NQ.val_nonneg _
      have htail' : ProfileTail U S ((1 : ℕ) : ZMod e) v (H h) := by
        simpa only [Nat.cast_one] using htails h (h / 2) (by omega) (by omega) v hv
      have hb' : ∀ᶠ n : ℕ in U, ((1 : ℕ) : ZMod e) * (n : ZMod e) = b := by
        simpa only [Nat.cast_one, one_mul] using hb
      have hcost := word_width_le_of_tail D hP
        (by simpa only [Nat.cast_one] using (isUnit_one : IsUnit (1 : ZMod e)))
        hH htail' hb' (fun _ : Fin 1 => i) (fun _ => hi') hres
      simp only [w, ite_eq_left (Or.inr hi')]
      apply le_max_of_le_left
      simp only [Fin.sum_univ_one, Nat.cast_one, one_mul] at hcost
      linarith only [hcost]
    · simp only [w, ite_eq_right (not_or_intro hi₀ hi')]
      exact le_max_right _ _
  have hlevel (h : ℕ) :
      ((G.removedLevel e Q.card h).val : ℝ) = min C (max A (max (1 - H h) 0)) := by
    simp [C, A, H, Spec.removedLevel, NQ.val_min, NQ.val_max, NQ.val_tsub, NQ.val_ofNat,
      Rat.cast_min, Rat.cast_max]
  have hlevW (h : ℕ) (hh : 2 ≤ h) (hh' : h ≤ 7) {i : ℕ} (hi : i ∈ B h) :
      w i ≤ C - (G.removedLevel e Q.card h).val := by
    have h₁ := hbase i
    have h₂ := htailWidth h hh hh' hi
    have h₃ := hw₀ i
    have key : min C (max A (max (1 - H h) 0)) ≤ C - w i := by
      rcases h₃.eq_or_lt with h0 | hpos
      · rw [← h0, sub_zero]
        exact min_le_left _ _
      · have h₂' : w i ≤ C - (1 - H h) := by
          rcases le_total (C - (1 - H h)) 0 with hx | hx
          · rw [max_eq_right hx] at h₂
            linarith
          · rwa [max_eq_left hx] at h₂
        exact (min_le_right _ _).trans (max_le (by linarith) (max_le (by linarith) (by linarith)))
    rw [hlevel]
    linarith
  -- Each label, then the sum.
  have hlabel (i : ℕ) : w i + unionLoad G e Q.card B i 2 6 G.cutoff ∅ ≤ C - A :=
    unionLoad_label (hbase i) (fun h hh hh' hi => hlevW h hh hh' hi) 6 2 G.cutoff ∅ le_rfl
      (by norm_num) (fun hi => absurd hi (Finset.notMem_empty i))
  have hcr := unionCredits_le hlow (fun h hh hh' => ⟨hBcount h hh hh', hBsub h⟩) 6 2 G.cutoff 0 ∅
    le_rfl (by norm_num) hlow (Nat.zero_le _) (Finset.empty_subset _)
  have htotal := Finset.sum_le_sum (s := Finset.range e) fun i _ => hlabel i
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at htotal
  -- The checked inequality `e (C - A) ≤ bench · e + credits`.
  have hval' := (NQ.le_iff _ _).mp hval
  have hvalR : (e : ℝ) * (C - A) ≤
      G.bench.val * e + (G.unionCredits e Q.card 2 6 G.cutoff 0).val := by
    have h' := (Rat.cast_le (K := ℝ)).mpr hval'
    simp only [NQ.val_mul, NQ.val_add, NQ.val_ofNat, NQ.val_tsub] at h'
    push_cast at h'
    rwa [max_eq_left (sub_nonneg.mpr hAC)] at h'
  have hsub : insert 0 E ⊆ Finset.range e := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact Finset.mem_range.mpr he
    · exact Finset.mem_range.mpr (Finset.mem_Ioo.mp (hE hi)).2
  have hsum : ∑ i ∈ Finset.range e, w i = (e : ℝ) * P C := by
    calc
      _ = ∑ i ∈ insert 0 E, w i := (Finset.sum_subset hsub fun i _ hi =>
        ite_eq_right (fun h => hi (Finset.mem_insert.mpr h))).symm
      _ = ∑ i ∈ insert 0 E, D.mass i := Finset.sum_congr rfl fun i hi =>
        ite_eq_left (Finset.mem_insert.mp hi)
      _ = _ := D.total.symm
  rw [hsum] at htotal
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  change P C ≤ _
  nlinarith only [htotal, hcr, hvalR, heR]

/-- **The moving sevenfold gate with removed-fiber tails.** For a spec checked by
`closedRemoved`, on multiples of its modulus with `low ≤ a ≤ high` and `bench < P(cutoff)`, a
window through `0 ≤ t ≤ cap` with `7t ≤ 1 + a` carries at most `β a`. A violation at an excluded
order is left to `hexcl`, which receives the order, target and support and the pure tails for
every cap at least `t` and `high`. -/
theorem sevenfoldGateRemoved {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    {G : Spec} {exact removed : List ℕ} {cases : List RCase}
    (hG : G.closedRemoved exact removed cases = true) (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, G.modulus ∣ n ∧ 0 < leastPositive (S n))
    (ha₀ : G.low.val ≤ a) (ha₁ : a ≤ G.high.val) (hex : G.bench.val < P G.cutoff.val)
    {t : ℝ} (ht : 0 ≤ t) (htcap : t ≤ G.cap.val) (hbudget : 7 * t ≤ 1 + a)
    (hexcl : ∀ (e : ℕ) (b : ZMod e) (Q : Finset (ZMod e)), e ∈ G.excluded → 0 < e →
      (e, Q.card) ∈ G.ranks → 0 ∈ Q → b ∉ sumFinset (fun _ : Fin 7 => Q) →
      Aperiodic (sumFinset (fun _ : Fin 7 => Q)) → (∀ᶠ n : ℕ in U, (n : ZMod e) = b) →
      (∀ c : NQ, t ≤ c.val → (G.high.val : ℝ) ≤ c.val → G.ordinary e Q.card = true →
        SevenTails U S { G with cap := c } e Q) → False) :
    windowMass P a t ≤ (G.rateNum / G.rateDen : ℝ) * a := by
  simp only [Spec.closedRemoved, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true] at hG
  obtain ⟨⟨⟨⟨⟨hden, hrate⟩, hlow⟩, hlowpos⟩, hhigh⟩, hranks⟩ := hG
  have hlowpos' : (0 : ℝ) < G.low.val := by
    have h := (NQ.lt_iff _ _).mp hlowpos
    rw [NQ.val_ofNat, Nat.cast_zero] at h
    exact_mod_cast h
  have hlow' : (G.low.val : ℝ) ≤ G.cutoff.val := by exact_mod_cast (NQ.le_iff _ _).mp hlow
  have hhigh' : (G.high.val : ℝ) ≤ G.cap.val := by exact_mod_cast (NQ.le_iff _ _).mp hhigh
  by_contra! hviol
  let x := fun n => leastPositive (S n)
  have ha : 0 < a := hlowpos'.trans_le ha₀
  have hx : IsActualPeriod U S x a := Row2.minimumPeriod hP (hclass.mono fun _ hn => hn.2) ha
  obtain ⟨e, T, b, Q, he, hr, hQ₀, hmiss, haper, hT, hm, hQ⟩ :=
    exists_sevenfold_profile hP hx hden hrate hclass ht hbudget hviol
  have : NeZero e := ⟨he.ne'⟩
  have hrank : G.rateNum * e < G.rateDen * Q.card := by
    obtain ⟨e', -, hr'⟩ := List.mem_flatMap.mp hr
    obtain ⟨j', hj', hpair⟩ := List.mem_map.mp hr'
    rw [Prod.mk.injEq] at hpair
    obtain ⟨rfl, rfl⟩ := hpair
    have hj := (List.mem_filter.mp hj').2
    simp only [Spec.isRank, Bool.and_eq_true, Nat.blt_eq] at hj
    exact hj.1.2
  have hQ' := hQ.mono fun _ hn => hn.2
  have htailsAt (c : NQ) (htc : t ≤ c.val) (hc : (G.high.val : ℝ) ≤ c.val)
      (hord : G.ordinary e Q.card = true) : SevenTails U S { G with cap := c } e Q :=
    fun h hh r hr' => sevenfold_profile_tail (G := { G with cap := c }) he hx hP.le_atTop hT hm
      hQ' hden hord hrank hviol htc ha₀ (ha₁.trans hc) hh hr'
  have htails (hord : G.ordinary e Q.card = true) : SevenTails U S G e Q :=
    htailsAt G.cap htcap hhigh' hord
  obtain ⟨θ, hθ, hθmax⟩ := exists_thin (U := U) (S := S) (x := x) (T := T) ⟨0, hQ₀⟩
  have hremoved (hnear : G.near e Q.card = true) : RemovedTails U S G e Q θ :=
    sevenfold_removed_tails he hx hP.le_atTop hT hm hQ' hθ hθmax hden hnear hrank hviol htcap ha₀
      (ha₁.trans hhigh')
  have hb := hQ.mono fun _ hn => hn.1
  have hclose := hranks (e, Q.card) hr
  rcases Bool.or_eq_true _ _ |>.mp hclose with hexc | hclosed
  · exact hexcl e b Q (List.contains_iff_mem.mp hexc) he hr hQ₀ hmiss haper hb htailsAt
  · have hle : P G.cutoff.val ≤ G.bench.val := by
      by_cases hexact : exact.contains e = true
      · rw [hexact, Bool.cond_true] at hclosed
        have hnear : G.near e Q.card = true := by
          have h := hclosed
          simp only [Spec.removedExactOK, Bool.and_eq_true] at h
          exact h.1.1
        exact removed_exact_profile_le hP he hθ hQ₀ hmiss hb (hclass.mono fun _ hn => hn.1)
          hclosed htails (hremoved hnear) ha₀ hlow'
      · rw [Bool.eq_false_iff.mpr hexact, Bool.cond_false] at hclosed
        by_cases hrem : removed.contains e = true
        · rw [hrem, Bool.cond_true] at hclosed
          have hnear : G.near e Q.card = true := by
            have h := hclosed
            simp only [Spec.removedIntegralOK, Bool.and_eq_true] at h
            exact h.1.1
          exact removed_integral_profile_le hP he hθ hQ₀ hmiss haper hb hclosed (hremoved hnear)
            ha₀ hlow'
        · rw [Bool.eq_false_iff.mpr hrem, Bool.cond_false] at hclosed
          exact integral_profile_le hP he hQ₀ hmiss haper hb hclosed htails ha₀ hlow'
    exact hex.not_ge hle

/-- **The sevenfold gate `z(t) ≤ 37a/250` on the 420 class** for `1/25 ≤ a ≤ 33/800`. If
`P(7/23) > 3/55`, a window through `0 ≤ t ≤ 7/23 - 4/25` with `7t ≤ 1 + a` carries at most
`37a/250`, given that order 11 is closed by the caller: `heleven` receives a two-label support
whose sevenfold sums omit the target, and the pure tails for every cap at least `t` and
`33/800`. -/
theorem sevenfoldHigh420 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (hclass : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (ha₀ : 1 / 25 ≤ a) (ha₁ : a ≤ 33 / 800) (hex : 3 / 55 < P (7 / 23)) {t : ℝ} (ht : 0 ≤ t)
    (hsmall : t ≤ 7 / 23 - 4 / 25) (hbudget : 7 * t ≤ 1 + a)
    (heleven : ∀ (b : ZMod 11) (Q : Finset (ZMod 11)), Q.card = 2 → 0 ∈ Q →
      b ∉ sumFinset (fun _ : Fin 7 => Q) → Aperiodic (sumFinset (fun _ : Fin 7 => Q)) →
      (∀ᶠ n : ℕ in U, (n : ZMod 11) = b) →
      (∀ c : NQ, t ≤ c.val → (33 / 800 : ℝ) ≤ c.val →
        SevenTails U S { high420 with cap := c } 11 Q) → False) :
    windowMass P a t ≤ 37 / 250 * a := by
  have h := sevenfoldGateRemoved high420_ok hP hclass
    (by norm_num [high420, NQ.val_ofFrac]; linarith)
    (by norm_num [high420, NQ.val_ofFrac]; linarith)
    (by norm_num [high420, NQ.val_ofFrac]; linarith) ht
    (by norm_num [high420, NQ.val_ofFrac]; linarith) hbudget ?_
  · norm_num [high420] at h
    linarith
  intro e b Q he _ hr hQ₀ hmiss haper hb htails
  have he' : e = 11 := by simpa [high420] using he
  subst he'
  have hj : Q.card = 2 := by
    obtain ⟨e', -, hr'⟩ := List.mem_flatMap.mp hr
    obtain ⟨j', hj', hpair⟩ := List.mem_map.mp hr'
    rw [Prod.mk.injEq] at hpair
    obtain ⟨rfl, hj'eq⟩ := hpair
    have hj := (List.mem_filter.mp hj').2
    simp only [Spec.isRank, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, high420] at hj
    omega
  have hord : high420.ordinary 11 Q.card = true := by rw [hj]; decide
  exact heleven b Q hj hQ₀ hmiss haper hb fun c htc hc =>
    htails c htc (by norm_num [high420, NQ.val_ofFrac]; linarith) hord

end Erdos361.T5b
