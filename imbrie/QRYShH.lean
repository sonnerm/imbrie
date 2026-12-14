import imbrie.QRM11L
import imbrie.QPRun
import imbrie.QPBXTCCertP
import imbrie.QPBXTCCert
import imbrie.QPT2CatDef
import imbrie.SLRows

/-! # QRYShH · case B and homogeneity: a frozen birth inside `v`'s block sees only `v`'s dilation

Log: `QR_YSH_log.md`. New file; no existing file edited.

**What is proved (the definitional half of `hhom`).** `CoreOwnAtP` makes the pivot map of `v`'s group equal to
`some v` exactly on the coordinates at the sites of `bbox_v`, together with `J_{−1}` when `0 ∈ bbox_v`. A
joint pair `y = dilB piv u x` therefore multiplies every such coordinate by the same factor `u v`. Let `b` be
any birth with `bbox_b ⊆ bbox_v ⊆ QuC e`. Then the disorders of `y` and of `u v • x` agree on M11L's read
set `AgreeRd` of `b` (`agree_dil`): field, transverse and bond at every site of `bbox_b`, and `J_{−1}` if
`0 ∈ bbox_b`. No other group row's dilation factor enters (`dil_eq_own`).

**What is not proved (the analytic half, paper; log §1).**
* Locality: `b`'s birth matrix in the gauge copy reads only `AgreeRd`. This is M11L's `BirthLocOwnR` (frozen,
  true on paper; CP_W10 §4.2), stated there for own pivots in the class run. It is needed for every frozen
  birth in the gauge copy `ZgCG`.
* Homogeneity: M11L's `RunScl`, extended to the gauge copy, where the frames come from `rotAc`, which is scale
  invariant (`QRM12W4b.rotAc_smul_pos`).

From these, `KgCG ρ x y b = u_v • KbG ρ x b`, which is `hhom` of `QRM12W4b.endGR_P6_hom`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun

namespace QRYShH
open SLRows QPBXTCCertP QPBXTCCert QPT2Cat QRM11L

variable {T : T2Par} {F : RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class}

/-- **A joint dilation acts on `v`'s own block by `v`'s factor alone.** -/
theorem dil_eq_own {G : DRGeoP} {C : I1BRun.Consts} {dstar : ℝ} {P : Plan T F γ L e n c C dstar}
    {v : Fin c.rows.length} {bv : PX.FH.BirthRec} (hb : CoreOwnAtP G P v bv)
    (u : Fin c.rows.length → ℝ) (x : crd (QuC e) → ℝ) (k : crd (QuC e))
    (hk : k.1.1 ∈ QUBxRowsRef.bbox F γ L bv.k bv.S ∨
      (k.1 = ((-1 : ℤ), 2) ∧ (0 : ℤ) ∈ QUBxRowsRef.bbox F γ L bv.k bv.S)) :
    dilB (P.d.pivot (P.d.group v)) u x k = u v * x k := by
  have hp : P.d.pivot (P.d.group v) k = some v := (hb.2.2.2.2.1 k).2 hk
  simp [dilB, hp]

/-- **The read set of a birth inside `v`'s block sees the joint dilation as the global one by `u v`.** -/
theorem agree_dil {G : DRGeoP} {C : I1BRun.Consts} {dstar : ℝ} {P : Plan T F γ L e n c C dstar}
    {v : Fin c.rows.length} {bv : PX.FH.BirthRec} (hb : CoreOwnAtP G P v bv) {b : PX.FH.BirthRec}
    (hsub : QUBxRowsRef.bbox F γ L b.k b.S ⊆ QUBxRowsRef.bbox F γ L bv.k bv.S)
    (hQ : QUBxRowsRef.bbox F γ L b.k b.S ⊆ QuC e)
    (u : Fin c.rows.length → ℝ) (x : crd (QuC e) → ℝ) :
    AgreeRd F γ L b (ofSample (QuC e) (dilB (P.d.pivot (P.d.group v)) u x))
      (smulD (u v) (ofSample (QuC e) x)) := by
  refine ⟨fun z hz => ?_, fun h0 => ?_⟩
  · have hq := hQ hz
    have h := fun a : Fin 3 => dil_eq_own hb u x ⟨(z, a), mem_crd hq a⟩ (Or.inl (hsub hz))
    simp only [ofSample, smulD, hq, dite_true]
    exact ⟨h 0, h 1, h 2⟩
  · by_cases hq : (-1 : ℤ) ∈ QuC e
    · have h := dil_eq_own hb u x ⟨((-1 : ℤ), 2), mem_crd hq 2⟩ (Or.inr ⟨rfl, hsub h0⟩)
      simp only [ofSample, smulD, hq, dite_true]
      exact h
    · simp only [ofSample, smulD, hq, dite_false, mul_zero]

end QRYShH
