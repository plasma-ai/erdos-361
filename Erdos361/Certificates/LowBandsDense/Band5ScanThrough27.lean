module

public import Erdos361.Certificates.LowBandsDense.Band5ScanTargets
import Erdos361.Certificates.LowBandsDense.Band5Scan.D08B04
import Erdos361.Certificates.LowBandsDense.Band5Scan.D09B03
import Erdos361.Certificates.LowBandsDense.Band5Scan.D16B04
import Erdos361.Certificates.LowBandsDense.Band5Scan.D16B08
import Erdos361.Certificates.LowBandsDense.Band5Scan.D17B01
import Erdos361.Certificates.LowBandsDense.Band5Scan.D18B06Orbit
import Erdos361.Certificates.LowBandsDense.Band5Scan.D19B01
import Erdos361.Certificates.LowBandsDense.Band5Scan.D22B02
import Erdos361.Certificates.LowBandsDense.Band5Scan.D23B01
import Erdos361.Certificates.LowBandsDense.Band5Scan.D24B12Orbit
import Erdos361.Certificates.LowBandsDense.Band5Scan.D25B05Orbit
import Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B03Orbit
import Erdos361.Certificates.LowBandsDense.Band5Scan.D27B09Orbit

/-! # Marked scan through order 27 using target-fixing units and seed hits -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan

open Band5FastEnumeration

/-- Each physical mark has a target-fixing image with a checked root. -/
theorem checked_representatives_through27 (d b : ℕ) [NeZero d]
    (hd : d < 28) (h : (d, b) ∈ targets) (j : ZMod d) :
    ∃ τ : ZMod d ≃+ ZMod d, τ (b : ZMod d) = b ∧ checkPrefix d b (τ j).val [] = true := by
  simp only [targets, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨AddEquiv.refl _, rfl, D08B04.checked j.val (ZMod.val_lt j)⟩
  · exact ⟨AddEquiv.refl _, rfl, D09B03.checked j.val (ZMod.val_lt j)⟩
  · exact ⟨AddEquiv.refl _, rfl, D16B04.checked j.val (ZMod.val_lt j)⟩
  · exact ⟨AddEquiv.refl _, rfl, D16B08.checked j.val (ZMod.val_lt j)⟩
  · exact ⟨AddEquiv.refl _, rfl, D17B01.checked j.val (ZMod.val_lt j)⟩
  · exact D18B06Orbit.checked j
  · exact ⟨AddEquiv.refl _, rfl, D19B01.checked j.val (ZMod.val_lt j)⟩
  · exact ⟨AddEquiv.refl _, rfl, D22B02.checked j.val (ZMod.val_lt j)⟩
  · exact ⟨AddEquiv.refl _, rfl, D23B01.checked j.val (ZMod.val_lt j)⟩
  · exact D24B12Orbit.checked j
  · exact D25B05Orbit.checked j
  · exact ⟨AddEquiv.refl _, rfl, D26B02.checked j.val (ZMod.val_lt j)⟩
  · exact D27B03Orbit.checked j
  · exact D27B09Orbit.checked j
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

end Erdos361.Certificates.LowBandsDense.Band5Scan
