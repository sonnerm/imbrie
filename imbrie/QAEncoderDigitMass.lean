import imbrie.QR3PCells

/-! Sum of the binary lengths of the local shell diameters. This is
additive along the whole expression, including nested principals and
all connector occurrences. -/

set_option autoImplicit false
noncomputable section

namespace QAEncoder.Digits
variable {L : ℕ}

def digits (U : Finset ℤ) : QPBXTC.CLEx L → ℕ
  | .opq _ => 0
  | .un _ _ _ _ a => digits U a
  | .word _ _ _ _ a _ _ _ _ as => digits U a + ∑ i, digits U (as i)
  | s@(.shell _ _ _ _ _ _ a _ _ _ _ _ as) =>
    QPT2Cat.nbits (QPBXFlow.hullLen (QR3P.loc U s.toL)) + digits U a + ∑ i, digits U (as i)

end QAEncoder.Digits
