import imbrie.PPDefs
import imbrie.QPBXTCCls
import imbrie.QPPiv9bReg
import imbrie.QPT2Cover
import imbrie.QRYCDistLam
import imbrie.QXFinal3

/-! # QRM7CN · the guard-nesting lemma (repair (R) of `coresW`)

Log: `QR_M7_CORESR_log.md`. New file. Repair (R) (Michael, 2026-12-09) drops from `QPClsWin.coresW` the
selected cores whose quantum interval lies in `b*`'s. The one consumer that needs more than the pure
`P_*` argument is `QRClsKP.witSpecR_F3g_P` (formerly `QRYCDistWit.witSpecR_F3g`), which puts every older core whose **guard** meets the row's
active set into `csW`. It needs: a core nested in `B*` has its guard inside `S*`.

* `guardNest_of_ladm` (generic): in a locally admissible history, `Q.k < Q'.k` and `Q.B ⊆ Q'.B` give
  `Q.S ⊆ Q'.S`. Stored cells only coarsen (`QRYCDist.contain`), and `S'` is a union of the cells present at
  `Q'.k` (`LAdm.cells`). All in `ℤ`; no `Λ` clipping enters.
* `guardNest_of_ladm'`: the same for `Q ≠ Q'`, `Q.k ≤ Q'.k` (two records of one clock are never nested,
  by (A4) `SameClockSep`).
* `guardNest_F3g`: on the actual local history at F3g, on the unit box.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open ImbrieModel QPT2Cover QXFinal3

namespace QRM7

open PP PX.FH QPPiv9b QRYCDist QPBXTCCls

/-- **Guard nesting (strict clocks).** An older record whose quantum interval lies in a newer one's has its
guard inside the newer guard. -/
theorem guardNest_of_ladm {F : FPar} {hard : ℕ → Iv → Bool} {Qi : Iv} {H : Hist}
    (hL : LAdm F hard Qi H) {Q Q' : BirthRec} (hQ : Q ∈ H) (hQ' : Q' ∈ H) (hk : Q.k < Q'.k)
    (hB : Q.B.Sub Q'.B) : Q.S.Sub Q'.S := by
  have hb : Q ∈ H.before Q'.k := by simp [Hist.before, hQ, hk]
  obtain ⟨C, hC, hsub⟩ := contain F.a (H.before Q'.k) CC.empty Q hb
  have hBS := hL.BS Q hQ
  have hBS' := hL.BS Q' hQ'
  have hle := Q.B.le
  have h1 : C.lo ≤ Q.S.lo := hsub.1
  have h2 : Q.S.hi ≤ C.hi := hsub.2
  have h3 : Q.S.lo ≤ Q.B.lo := hBS.1
  have h4 : Q.B.hi ≤ Q.S.hi := hBS.2
  have h5 : Q'.S.lo ≤ Q'.B.lo := hBS'.1
  have h6 : Q'.B.hi ≤ Q'.S.hi := hBS'.2
  have h7 : Q'.B.lo ≤ Q.B.lo := hB.1
  have h8 : Q.B.hi ≤ Q'.B.hi := hB.2
  have hCm : C.Meets Q'.S := ⟨by omega, by omega⟩
  have hCs := hL.cells Q' hQ' C hC hCm
  exact ⟨by have := hsub.1; have := hCs.1; omega, by have := hsub.2; have := hCs.2; omega⟩

/-- **Guard nesting**, for distinct records with `Q.k ≤ Q'.k`: equal clocks are excluded by (A4). -/
theorem guardNest_of_ladm' {F : FPar} {hard : ℕ → Iv → Bool} {Qi : Iv} {H : Hist}
    (hL : LAdm F hard Qi H) {Q Q' : BirthRec} (hQ : Q ∈ H) (hQ' : Q' ∈ H) (hne : Q ≠ Q')
    (hk : Q.k ≤ Q'.k) (hB : Q.B.Sub Q'.B) : Q.S.Sub Q'.S := by
  rcases hk.lt_or_eq with hlt | heq
  · exact guardNest_of_ladm hL hQ hQ' hlt hB
  · exfalso
    have h1 : Q'.B.lo ≤ Q.B.lo := hB.1
    have h2 : Q.B.hi ≤ Q'.B.hi := hB.2
    have h3 := Q.B.le
    have hm : Q.B.Meets Q'.B := ⟨by omega, by omega⟩
    have h0 : Q.B.gap Q'.B = 0 := (PP.gap_spec Q.B Q'.B).1 hm
    have hsym : Q'.B.gap Q.B = 0 := by rw [(PP.gap_spec Q'.B Q.B).2.2.2]; exact h0
    rcases QRYCDist.pw_or hL.sep hQ hQ' hne with h | h
    · have := h heq; omega
    · have := h heq.symm; omega

section F3g
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {q : Par} {γ : ℝ}

/-- **Guard nesting on the run at F3g** (unit box): two distinct records of the actual local history,
the first of clock at most the second's and with quantum interval inside the second's, have nested
guards. -/
theorem guardNest_F3g (hγ : (F3g Crec P q).InRange γ) {ω : Disorder} (hω : AJGood.UnitBox ω) (L j : ℕ)
    (i : (St (F3g Crec P q) γ ω L j).ord.idx) {Q Q' : BirthRec} (hQ : Q ∈ histF (F3g Crec P q) γ L ω j i)
    (hQ' : Q' ∈ histF (F3g Crec P q) γ L ω j i) (hne : Q ≠ Q') (hk : Q.k ≤ Q'.k) (hB : Q.B.Sub Q'.B) :
    Q.S.Sub Q'.S :=
  guardNest_of_ladm' (ladm_histF (QXFinal.legal_X P.densityBound hγ) hω L j (key (F3g Crec P q) γ ω L j i))
    hQ hQ' hne hk hB

end F3g

end QRM7
