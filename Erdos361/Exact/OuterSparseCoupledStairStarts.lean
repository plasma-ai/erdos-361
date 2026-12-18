module

public import Erdos361.Certificates.BandsCoupled.BranchSound
import Erdos361.Certificates.BandsCoupled.Band10
import Erdos361.Certificates.BandsCoupled.Band11
import Erdos361.Certificates.BandsCoupled.Band12
import Erdos361.Certificates.BandsCoupled.Band13
import Erdos361.Certificates.BandsCoupled.Band14
import Erdos361.Certificates.BandsCoupled.Band15
import Erdos361.Certificates.BandsCoupled.Band16
import Erdos361.Certificates.BandsCoupled.Band17

/-! # Starting denominators for the coupled bands

The selected branches pass their original checks, and every
starting point lies on the grid. This rules out equality in the
initial staircase bound.
-/

@[expose] public section

namespace Erdos361.Reciprocal

open Certificates Certificates.BandsCoupled

private theorem outer_branches_on_grid {m k : ℕ} {A : NQ} {pairs : List (Spec × Branch)}
    (hs : specsSame (topSpecs m k) (pairs.map Prod.fst) = true)
    (hg : pairs.all (fun q => decide (q.2.start.den ∣ grid)) = true)
    (hb : ∀ q ∈ pairs, branchOK m k A q.1 q.2 = true) :
    ∀ tp ∈ topSpecs m k, ∃ b, branchOK m k A tp b = true ∧ b.start.den ∣ grid := by
  intro tp htp
  rw [specsSame_eq hs] at htp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp htp
  exact ⟨q.2, hb q hq, of_decide_eq_true (List.all_eq_true.mp hg q hq)⟩

set_option maxRecDepth 4096 in
theorem band10_branches_strict :
    ∀ tp ∈ topSpecs 27720 10,
      ∃ b, branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ tp b = true ∧
        b.start.den ∣ grid :=
  outer_branches_on_grid band10_tops (by decide +kernel)
    (List.forall_mem_append.mpr <| And.intro band10Pairs0_ok <|
    List.forall_mem_append.mpr <| And.intro band10Pairs1_ok <|
    List.forall_mem_append.mpr <| And.intro band10Pairs2_ok <|
    List.forall_mem_append.mpr <| And.intro band10Pairs3_ok <|
    List.forall_mem_append.mpr <| And.intro band10Pairs4_ok <|
    band10Pairs5_ok)

set_option maxRecDepth 4096 in
theorem band11_branches_strict :
    ∀ tp ∈ topSpecs 27720 11,
      ∃ b, branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ tp b = true ∧
        b.start.den ∣ grid :=
  outer_branches_on_grid band11_tops (by decide +kernel)
    (List.forall_mem_append.mpr <| And.intro band11Pairs0_ok <|
    List.forall_mem_append.mpr <| And.intro band11Pairs1_ok <|
    List.forall_mem_append.mpr <| And.intro band11Pairs2_ok <|
    List.forall_mem_append.mpr <| And.intro band11Pairs3_ok <|
    List.forall_mem_append.mpr <| And.intro band11Pairs4_ok <|
    List.forall_mem_append.mpr <| And.intro band11Pairs5_ok <|
    band11Pairs6_ok)

set_option maxRecDepth 4096 in
theorem band12_branches_strict :
    ∀ tp ∈ topSpecs 360360 12,
      ∃ b, branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ tp b = true ∧
        b.start.den ∣ grid :=
  outer_branches_on_grid band12_tops (by decide +kernel)
    (List.forall_mem_append.mpr <| And.intro band12Pairs0_ok <|
    List.forall_mem_append.mpr <| And.intro band12Pairs1_ok <|
    List.forall_mem_append.mpr <| And.intro band12Pairs2_ok <|
    List.forall_mem_append.mpr <| And.intro band12Pairs3_ok <|
    List.forall_mem_append.mpr <| And.intro band12Pairs4_ok <|
    band12Pairs5_ok)

set_option maxRecDepth 4096 in
theorem band13_branches_strict :
    ∀ tp ∈ topSpecs 360360 13,
      ∃ b, branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ tp b = true ∧
        b.start.den ∣ grid :=
  outer_branches_on_grid band13_tops (by decide +kernel)
    (List.forall_mem_append.mpr <| And.intro band13Pairs0_ok <|
    List.forall_mem_append.mpr <| And.intro band13Pairs1_ok <|
    List.forall_mem_append.mpr <| And.intro band13Pairs2_ok <|
    List.forall_mem_append.mpr <| And.intro band13Pairs3_ok <|
    List.forall_mem_append.mpr <| And.intro band13Pairs4_ok <|
    List.forall_mem_append.mpr <| And.intro band13Pairs5_ok <|
    List.forall_mem_append.mpr <| And.intro band13Pairs6_ok <|
    List.forall_mem_append.mpr <| And.intro band13Pairs7_ok <|
    List.forall_mem_append.mpr <| And.intro band13Pairs8_ok <|
    List.forall_mem_append.mpr <| And.intro band13Pairs9_ok <|
    band13Pairs10_ok)

set_option maxRecDepth 4096 in
theorem band14_branches_strict :
    ∀ tp ∈ topSpecs 360360 14,
      ∃ b, branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ tp b = true ∧
        b.start.den ∣ grid :=
  outer_branches_on_grid band14_tops (by decide +kernel)
    (List.forall_mem_append.mpr <| And.intro band14Pairs0_ok <|
    List.forall_mem_append.mpr <| And.intro band14Pairs1_ok <|
    List.forall_mem_append.mpr <| And.intro band14Pairs2_ok <|
    band14Pairs3_ok)

set_option maxRecDepth 4096 in
theorem band15_branches_strict :
    ∀ tp ∈ topSpecs 720720 15,
      ∃ b, branchOK 720720 15 ⟨17359218958081, 499999999999999⟩ tp b = true ∧
        b.start.den ∣ grid :=
  outer_branches_on_grid band15_tops (by decide +kernel)
    (List.forall_mem_append.mpr <| And.intro band15Pairs0_ok <|
    band15Pairs1_ok)

set_option maxRecDepth 4096 in
theorem band16_branches_strict :
    ∀ tp ∈ topSpecs 12252240 16,
      ∃ b, branchOK 12252240 16 ⟨1268634650283, 39999999999999⟩ tp b = true ∧
        b.start.den ∣ grid :=
  outer_branches_on_grid band16_tops (by decide +kernel)
    (band16Pairs0_ok)

set_option maxRecDepth 4096 in
theorem band17_branches_strict :
    ∀ tp ∈ topSpecs 12252240 17,
      ∃ b, branchOK 12252240 17 ⟨7280573278979, 249999999999999⟩ tp b = true ∧
        b.start.den ∣ grid :=
  outer_branches_on_grid band17_tops (by decide +kernel)
    (band17Pairs0_ok)

end Erdos361.Reciprocal
