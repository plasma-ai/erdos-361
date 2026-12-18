module

public import Erdos361.Certificates.BandsScalar.Main
public import Erdos361.Certificates.BandsScalar.StairSound
public import Erdos361.Certificates.BandsScalar.TraceData

/-! # The scalar branch traces on all bands from eighteen through 224 -/

@[expose] public section

namespace Erdos361.Certificates.BandsScalar

/-- Each checked group of affine branches has a single arity profile supplying every trace. -/
theorem data_has_profile {k : ℕ} {bs : List Branch} (hb : (k, bs) ∈ data) :
    ∃ p : Profile, (p, bs) ∈ traces ∧ p.index = k ∧ profileOK p = true ∧
      ∀ b ∈ bs, BranchTrace k b (profileSmall p) (profileLarge p) := by
  rw [← traces_data] at hb
  obtain ⟨⟨p,bs'⟩, hp, heq⟩ := List.mem_map.mp hb
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
  have hh := List.all_eq_true.mp traces_ok _ hp
  simp only [Bool.and_eq_true] at hh
  exact ⟨p, hp, rfl, hh.1, fun b h => traceOK_sound hh.1 (List.all_eq_true.mp hh.2 b h)⟩

end Erdos361.Certificates.BandsScalar
