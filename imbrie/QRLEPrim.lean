import imbrie.QRLEPrimSplit
import imbrie.QRLEPrimShell

/-! # QRLEPrim · `LocPrimStmt`: the completed primitives of two related states agree

The split half is `QRLEPrimSplit.split_eq` (conjugation by the cell gates of the cells meeting the support, the
chain of the cores along the register with the read sets `coreRd`), the shells half is
`QRLEPrimShell.prim_shells` (the shells read the plus label only inside `K`, the weights of the completed state
factor over the pairwise disjoint cores) and the support clause is `I1MSupp.shellS_supp`. -/

set_option autoImplicit false

noncomputable section

namespace QRLE

theorem locPrim (par : I1FRun.Params) : LocPrimStmt par := by
  intro L P P' Km K Zn Zn' x x' hKm _ hv hn hn' ps ps' hF hgt e hva cg g hg
  refine ⟨?_, ?_, ?_⟩
  · exact split_eq par e hva cg ps ps' hv.z hv.z' hKm hv.hK hF hgt g hg
  · intro u hu
    exact (prim_shells hKm hv hn hn' ps.disj hF hgt e hva g hg).1 u hu
  · intro t ht
    exact (prim_shells hKm hv hn hn' ps.disj hF hgt e hva g hg).2 t ht

end QRLE
