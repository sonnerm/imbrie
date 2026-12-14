import imbrie.QLRun

/-! # QURLTrans · values along a composed relation: `LocEq` is transitive

Round QA, worker QURL (the local transfer `LocEq Kb (runT … j).Y (fRun … j)`, first brick; on upstream
EXB). Log: `QU_RL_log.md` §9.

`QP_EXB_log.md` §4: the local transfer along the run "needs `ValAgree` along `LocIso.trans`". Proved:
`valAgree_trans` (equal operators of corresponding atoms, ordinary and pending records survive the
composition `I1RLDefs.LocIso.trans`), hence `locEq_trans` (`QLRun.LocEq K` is transitive). With
`QLRun.LocEq.refl`, `LocEq.symm` it is an equivalence relation on states with the same names inside
`K`, so one-pass statements (completed pass ~ `gpassF`; QL's `passVal_near`: `gpassF` ~ `gpassF`)
chain along the run. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open PX.PW

namespace QURLTrans

variable {L : ℕ} {K : Finset (Fin L)} {Y Y' Y'' : GState L}

/-- **Values agree along the composition of two relations.** -/
theorem valAgree_trans (e : I1RLDefs.LocIso K Y Y') (e' : I1RLDefs.LocIso K Y' Y'')
    (h : I1RPVal.ValAgree e) (h' : I1RPVal.ValAgree e') : I1RPVal.ValAgree (e.trans e') where
  atom := fun x => (h'.atom (e.ea x)).trans (h.atom x)
  ord := fun i => (h'.ord (e.eo i)).trans (h.ord i)
  pend := fun q => (h'.pend (e.ep q)).trans (h.pend q)

/-- **`LocEq K` is transitive.** -/
theorem locEq_trans (h : QLRun.LocEq K Y Y') (h' : QLRun.LocEq K Y' Y'') : QLRun.LocEq K Y Y'' := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  exact ⟨e.trans e', valAgree_trans e e' he he'⟩

end QURLTrans
