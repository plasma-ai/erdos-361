module

public import Erdos361.Exact.FourthProfileLiteralDefs
public import Erdos361.Certificates.LiteralConductor.Case16_4
public import Erdos361.Certificates.LiteralConductor.Case16_8
public import Erdos361.Certificates.LiteralConductor.Case18_6
public import Erdos361.Certificates.LiteralConductor.Case24_12
public import Erdos361.Certificates.LiteralConductor.Case25_5
public import Erdos361.Certificates.LiteralConductor.Case27_3
public import Erdos361.Certificates.LiteralConductor.Case27_9

/-! # Tight rows on the seven literal conductor covers -/

@[expose] public section

namespace Erdos361.Certificates.LiteralConductor

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem literal_tight_16_4 (k : ℕ) :
    (dualsCase16_4 k).all (literalTight 16) = true := by
  match k with
  | 0 => decide +kernel
  | 1 => decide +kernel
  | 2 => decide +kernel
  | 3 => decide +kernel
  | 4 => decide +kernel
  | 5 => decide +kernel
  | _ + 6 => rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem literal_tight_16_8 (k : ℕ) :
    (dualsCase16_8 k).all (literalTight 16) = true := by
  match k with
  | 0 => decide +kernel
  | 1 => decide +kernel
  | 2 => decide +kernel
  | 3 => decide +kernel
  | 4 => decide +kernel
  | _ + 5 => rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem literal_tight_18_6 (k : ℕ) :
    (dualsCase18_6 k).all (literalTight 18) = true := by
  match k with
  | 0 => decide +kernel
  | 1 => decide +kernel
  | 2 => decide +kernel
  | 3 => decide +kernel
  | 4 => decide +kernel
  | 5 => decide +kernel
  | _ + 6 => rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem literal_tight_24_12 (k : ℕ) :
    (dualsCase24_12 k).all (literalTight 24) = true := by
  match k with
  | 0 => decide +kernel
  | 1 => decide +kernel
  | 2 => decide +kernel
  | 3 => decide +kernel
  | 4 => decide +kernel
  | 5 => decide +kernel
  | 6 => decide +kernel
  | 7 => decide +kernel
  | 8 => decide +kernel
  | _ + 9 => rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem literal_tight_25_5 (k : ℕ) :
    (dualsCase25_5 k).all (literalTight 25) = true := by
  match k with
  | 0 => decide +kernel
  | 1 => decide +kernel
  | 2 => decide +kernel
  | 3 => decide +kernel
  | 4 => decide +kernel
  | 5 => decide +kernel
  | 6 => decide +kernel
  | 7 => decide +kernel
  | _ + 8 => rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem literal_tight_27_3 (k : ℕ) :
    (dualsCase27_3 k).all (literalTight 27) = true := by
  match k with
  | 0 => decide +kernel
  | 1 => decide +kernel
  | 2 => decide +kernel
  | 3 => decide +kernel
  | 4 => decide +kernel
  | 5 => decide +kernel
  | 6 => decide +kernel
  | 7 => decide +kernel
  | _ + 8 => rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem literal_tight_27_9 (k : ℕ) :
    (dualsCase27_9 k).all (literalTight 27) = true := by
  match k with
  | 0 => decide +kernel
  | 1 => decide +kernel
  | 2 => decide +kernel
  | 3 => decide +kernel
  | 4 => decide +kernel
  | 5 => decide +kernel
  | 6 => decide +kernel
  | 7 => decide +kernel
  | _ + 8 => rfl

end Erdos361.Certificates.LiteralConductor
