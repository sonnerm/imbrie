import imbrie.QPCISceneInter
import imbrie.QPCISceneHerm
import imbrie.QPCI
import imbrie.QPRaise

/-! # QPCIScene (package CI2a): the test state, and the assembly of `CIHyp` for the run

Round QA (2026-12-07), package **CI2a** (follow-up of CI2). Log: `QP_CI2A_log.md`.

Proved here (ingredients of `QPCI.Scene`, CP2 (10), §6.3):

* `physH_replay` — **CP2 (10)** at the actual test state: `U H_Λ U* = S* (D + Σ_𝒢 F + Σ_𝒬 F) S`
  (`J9.replay` of the intermediate state of the (ZN) pass, `QPCI.passZ_interWF`).
* `ord_floor` — **CP2 §6.3, first sentence**: every ordinary record of the test state has grade
  `≥ b = a(j+2)` (`InterWF.j4ord`); so no ordinary record is retained in `M₁`, all of them are tail.
* `pend_origin` — the register origin `(I_o, n_o, nz)` of every pending record is the creation
  witness of CP2 §6.1 for pending records, stored in `GState` (`P2`: `I_o ⊆ I(ext_q)`,
  anchor `∈ I_o`; `P3`: reach form; `OFloor b`; live).

Assembly: `ciHyp_run` builds `QPCI.CIHyp` from `LegalRunHyp`, `RateHyp` (CP2 (7) at `(c.μ, c.S)`),
`Scene`, `EpsCI`, `DimC` (`Inter` and `HermPhys` discharged; `Scene` stays a hypothesis, see the
log, §2). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Matrix MBL
open ImbrieModel PX PX.PW PX.RP QPRaise

namespace QPCI

variable {F : QPRun.RuleFam} {γ : ℝ} {C θ0 β' : ℝ} {K : Count.Consts}

/-- The clock of the test state is `j + 1`. -/
theorem passZ_k (F : QPRun.RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ) :
    (passZ F γ ω L j).st.k = j + 1 := by
  rw [gpassZ_k]; exact QPKeys.clock F γ ω L j

/-- **CP2 (10) at the actual test state**: in physical coordinates, `U H_Λ U*` is the replay
`S* (D + Σ_𝒢 F + Σ_𝒬 F) S` of the state after the (ZN) pass. -/
theorem physH_replay (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) {ω : Disorder}
    (hω : AJGood.UnitBox ω) (L j : ℕ) :
    physH F γ ω L j = star ((passZ F γ ω L j).st.S : Op L) *
      ((passZ F γ ω L j).st.D + ∑' i, ((passZ F γ ω L j).st.ord.entry i).op +
        ∑' q, ((passZ F γ ω L j).st.pend.entry q).op) * ((passZ F γ ω L j).st.S : Op L) := by
  have hr := (passZ_interWF h hω L j).j9.replay
  set Z := (passZ F γ ω L j).st with hZ
  change Z.work (boxHam (F.Pr γ ω).γ ω 0 L) =
    Z.D + ∑' i, (Z.ord.entry i).op + ∑' q, (Z.pend.entry q).op at hr
  rw [← hr]
  have hS1 : star (Z.S : Op L) * (Z.S : Op L) = 1 := Unitary.coe_star_mul_self Z.S
  unfold physH State.work Imbrie.inEigenbasis State.frame
  rw [← hZ]
  have hm : ((Z.S * Z.U : unitaryGroup (Config L) ℂ) : Op L) = (Z.S : Op L) * (Z.U : Op L) := rfl
  rw [hm, star_mul]
  have hγ : (F.Pr γ ω).γ = (F.P γ).γ := rfl
  rw [hγ]
  simp only [← mul_assoc, hS1, one_mul]
  rw [mul_assoc _ (star (Z.S : Op L)) (Z.S : Op L), hS1, mul_one]

/-- **CP2 §6.3, the ordinary floor**: every ordinary record of the test state of stage `j + 1`
has grade at least `b = a(j+2)`. -/
theorem ord_floor (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) {ω : Disorder}
    (hω : AJGood.UnitBox ω) (L j : ℕ) (i : (passZ F γ ω L j).st.ord.idx) :
    (F.P γ).a (j + 2) ≤ ((passZ F γ ω L j).st.ord.entry i).grade := by
  have h4 := (passZ_interWF h hω L j).j4ord i
  change (F.Pr γ ω).b (passZ F γ ω L j).st.k ≤ _ at h4
  rw [passZ_k] at h4
  exact h4

/-- The pending laws of the test state (`PendInter` of the (ZN) pass). -/
theorem passZ_pendInter (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) {ω : Disorder}
    (hω : AJGood.UnitBox ω) (L j : ℕ) : PendInter (F.Pr γ ω) (passZ F γ ω L j) := by
  have hG := (QPFacts.run_inv h hω L j).1
  have hV : (F.Pr γ ω).Valid := PX.SH.withRq_valid F.bp h.valid
  exact (gpassZ_laws (L := L) (F.Pr γ ω) ω 0 θ0 K hV
    (PX.SJ.withRq_small F.bp (F.P γ) ω 0 h.small_θ)
    (PX.SJ.withRq_compat F.bp (F.P γ) ω 0 h.compat) hω).pend _ hG

/-- **The creation witness of a pending record is stored** (CP2 §6.1, "a residual origin has its
creation interval `I_o`"): the register origin of every pending record of the test state is live,
of grade `1 ≤ n_o ≤ p_q < b`, its interval is a nonempty interval inside the extent and contains
the anchor; the extent exceeds the cells meeting `I_o` by at most `s(p_q − n_o)` cells. -/
theorem pend_origin (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) {ω : Disorder}
    (hω : AJGood.UnitBox ω) (L j : ℕ) (q : (passZ F γ ω L j).st.pend.idx) :
    let Z := passZ F γ ω L j
    Z.geo.live (Z.orig q) = true ∧ 1 ≤ (Z.ori q).n ∧ (Z.ori q).n ≤ (Z.st.pend.entry q).grade ∧
      (Z.ori q).n < (F.P γ).a (j + 2) ∧
      PKOutputs.IsInterval (Z.ori q).I ∧ (Z.ori q).I.Nonempty ∧
      (Z.ori q).I ⊆ Z.st.part.phys (Z.st.pend.entry q).base ∧
      (Z.st.pend.entry q).anchor ∈ (Z.ori q).I ∧
      ((Z.st.pend.entry q).base \ Z.st.part.meeting (Z.ori q).I).card + (F.Pr γ ω).s * (Z.ori q).n ≤
        (F.Pr γ ω).s * (Z.st.pend.entry q).grade := by
  intro Z
  have hp := passZ_pendInter h hω L j
  have hfl := hp.ofl (Z.orig q) (hp.live q)
  change (Z.ori q).n < (F.Pr γ ω).b Z.st.k at hfl
  rw [passZ_k] at hfl
  exact ⟨hp.live q, hp.p3.npos q, hp.p3.grade q, hfl, (hp.p2.ival q).1, (hp.p2.ival q).2,
    hp.p2.sub q, hp.p2.anchor q, hp.p3.reach q⟩

/-! ## Assembly -/

/-- **`CIHyp` for the actual run**: `Inter` (`QPCI.inter`) and `HermPhys` (`QPCI.hermPhys`) are
proved from `LegalRunHyp` and the rate hypothesis; `Scene`, `EpsCI`, `DimC` are passed through. -/
theorem ciHyp_run {M : CD.Params} {c : CIPar}
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) (hr : RateHyp F γ C K c.μ c.S)
    (hs : Scene F γ c) (he : EpsCI F γ c) (hd : DimC M F) : CIHyp M F γ c :=
  ⟨inter h hr, hermPhys h, hs, he, hd⟩

end QPCI
