module

public import Erdos361.Certificates.Row3Triples.Sound
public import Erdos361.Certificates.T6Order50.CoreData
public import Erdos361.Certificates.T6TripledWidths.CoreCoverage
public import Erdos361.Certificates.Row3Triples.Data16
public import Erdos361.Certificates.Row3Triples.Data17
public import Erdos361.Certificates.Row3Triples.Data18
public import Erdos361.Certificates.Row3Triples.Data19
public import Erdos361.Certificates.Row3Triples.Data23
public import Erdos361.Certificates.Row3Triples.Data24
public import Erdos361.Certificates.Row3Triples.Data25
public import Erdos361.Certificates.Row3Triples.Data29
public import Erdos361.Certificates.Row3Triples.Data32
public import Erdos361.Certificates.Row3Triples.Data36
public import Erdos361.Certificates.Row3Triples.Data38
public import Erdos361.Certificates.Row3Triples.Data41
public import Erdos361.Certificates.Row3Triples.Data47
public import Erdos361.Certificates.Row3Triples.Data50
public import Erdos361.Certificates.Row3Triples.Data53

/-! # The tripled pair of row 3: the cover

Every key of the tripled width tables at the orders of row 3 (`knownKeys`), and every order-50
core (`T6Order50.cores`, target `10`), is a checked key. Its facts then bound the total mass of
zero and the present labels by `μ e` (`known_sound`, `core50_sound`), and its core lies below its
order (`known_support`, `core50_support`). -/

@[expose] public section

namespace Erdos361.Certificates.Row3Triples

open Row3Supports (powerFrom)
open T6TripledWidths (CoreKey knownKeys)

/-- The masks of the `k`-fold sums of a core, `k = 1, …, 4`. -/
def masksOf (e : ℕ) (l : List ℕ) : List ℕ := (List.range 4).map fun k => powerFrom e 1 l (k + 1)

/-- Every checked key. -/
def allKeys : List Key := keys16 ++ keys17 ++ keys18 ++ keys19 ++ keys23 ++ keys24 ++ keys25 ++ keys29 ++ keys32 ++ keys36 ++ keys38 ++ keys41 ++ keys47 ++ keys50 ++ keys53

theorem allKeys_ok : allKeys.all keyOK = true := by
  simp only [allKeys, List.all_append, keys16_ok, keys17_ok, keys18_ok, keys19_ok, keys23_ok, keys24_ok, keys25_ok, keys29_ok, keys32_ok, keys36_ok, keys38_ok, keys41_ok, keys47_ok, keys50_ok, keys53_ok, Bool.and_self]

/-- The orders of row 3 in the tripled width tables. -/
def tableOrders : List ℕ := [16, 17, 18, 19, 23, 24, 25, 29, 32, 36, 38, 41, 47, 53]

/-- Whether a key with order `e`, target `t` and core `l` is checked. -/
def listed (e t : ℕ) (l : List ℕ) : Bool :=
  allKeys.any fun K => K.order == e && K.target == t && K.support == l

theorem known_listed :
    knownKeys.all (fun k => !(tableOrders.contains k.order) || listed k.order k.target k.support) =
      true := by
  decide +kernel

theorem cores_listed : T6Order50.cores.all (listed 50 10) = true := by
  decide +kernel

/-- A listed key bounds the masses of every set of present labels with its facts. -/
theorem listed_sound {e t : ℕ} {l : List ℕ} (h : listed e t l = true) {E : Finset ℕ}
    {m height : ℕ → ℝ} (hF : Facts e t (masksOf e l) E m height) :
    ∑ r ∈ insert 0 E, m r ≤ e * (3 / 55) := by
  obtain ⟨K, hK, hmatch⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hmatch
  have hok := List.all_eq_true.mp allKeys_ok K hK
  have hmasks : K.masks = masksOf K.order K.support := by
    have h' := hok
    simp only [keyOK, Bool.and_eq_true, beq_iff_eq] at h'
    exact h'.1.1.1.2
  rw [← hmasks] at hF
  exact keyOK_sound hok hF

/-- A listed core lies below its order. -/
theorem listed_support {e t : ℕ} {l : List ℕ} (h : listed e t l = true) : ∀ r ∈ l, r < e := by
  obtain ⟨K, hK, hmatch⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hmatch
  have hok := List.all_eq_true.mp allKeys_ok K hK
  simp only [keyOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hok
  exact hok.1.1.1.1.1.2

/-- A key of the tripled width tables at an order of row 3 lies below its order. -/
theorem known_support {e t : ℕ} {l : List ℕ} (he : e ∈ tableOrders)
    (hkey : (⟨e, t, l⟩ : CoreKey) ∈ knownKeys) : ∀ r ∈ l, r < e := by
  have h := List.all_eq_true.mp known_listed _ hkey
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem.mpr he] at h
  exact listed_support (h.resolve_left (by simp))

/-- An order-50 core lies below `50`. -/
theorem core50_support {l : List ℕ} (hl : l ∈ T6Order50.cores) : ∀ r ∈ l, r < 50 :=
  listed_support (List.all_eq_true.mp cores_listed l hl)

/-- A key of the tripled width tables at an order of row 3 bounds the masses with its facts. -/
theorem known_sound {e t : ℕ} {l : List ℕ} (he : e ∈ tableOrders)
    (hkey : (⟨e, t, l⟩ : CoreKey) ∈ knownKeys) {E : Finset ℕ} {m height : ℕ → ℝ}
    (hF : Facts e t (masksOf e l) E m height) : ∑ r ∈ insert 0 E, m r ≤ e * (3 / 55) := by
  have h := List.all_eq_true.mp known_listed _ hkey
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem.mpr he] at h
  exact listed_sound (h.resolve_left (by simp)) hF

/-- An order-50 core with target `10` bounds the masses with its facts. -/
theorem core50_sound {l : List ℕ} (hl : l ∈ T6Order50.cores) {E : Finset ℕ} {m height : ℕ → ℝ}
    (hF : Facts 50 10 (masksOf 50 l) E m height) : ∑ r ∈ insert 0 E, m r ≤ 50 * (3 / 55) := by
  have h := List.all_eq_true.mp cores_listed l hl
  exact_mod_cast listed_sound h hF

end Erdos361.Certificates.Row3Triples
