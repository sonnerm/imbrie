import imbrie.I1RLDefs
import imbrie.QPRun

/-! # QPEXBMeta · package EXB, part 1: selection and box transfer along a `LocIso`

Round QA, package **EXB**; log `QP_EXB_log.md`.

* `prin_core`: selection and the box transfer along a `LocIso` given finiteness of the local
  selected set and agreement of the two registers' cell collars `PP.preimage … (12 a_k)` at the
  booking.
* `Pr_b`, `Pr_reach`: `b` and `reach` agree at `F.Pr γ ω` and `F.Pr γ ω'` (`RT.withRq` changes
  `rq` only). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW PX.RS PX.RP QPRun

namespace QPEXB
open I1RLDefs

variable {L : ℕ}

/-- **Selection and the box transfer along a `LocIso`** (metadata only). -/
theorem prin_core {K : Finset (Fin L)} {Y Y' : GState L} (e : LocIso K Y Y') {X X' : State L}
    (hX : Y.st = X) (hX' : Y'.st = X') (P P' : PX.Params) (bp : BoxPar) (o : ℤ) (R R' : PP.Reg)
    (ha : P'.a = P.a) (hb : P'.b = P.b) (hreach : ∀ k, reach bp P' k = reach bp P k)
    (i : X.ord.idx) (hiK : insert (X.ord.entry i).anchor (X.part.phys (X.ord.entry i).book) ⊆ K)
    (hsel : i ∈ Weak.sel P X) (hfin : (Weak.selSet P' X').Finite)
    (hctx : PP.preimage R'.cells (ivOf (X.part.phys (X.ord.entry i).book)) (12 * P.a X.k) =
      PP.preimage R.cells (ivOf (X.part.phys (X.ord.entry i).book)) (12 * P.a X.k)) :
    ∃ i' : X'.ord.idx, i' ∈ Weak.sel P' X' ∧ (X'.ord.entry i').grade = (X.ord.entry i).grade ∧
      boxG bp P' o R' X' i' = boxG bp P o R X i ∧
      X'.part.phys (X'.ord.entry i').book = X.part.phys (X.ord.entry i).book := by
  subst hX hX'
  set io : OSub K Y := ⟨i, hiK⟩ with hio
  have hk : Y'.st.k = Y.st.k := e.k_eq
  have hbk : Y'.st.part.phys (Y'.st.ord.entry (e.eo io).1).book =
      Y.st.part.phys (Y.st.ord.entry i).book := e.eo_book io
  have hg : (Y'.st.ord.entry (e.eo io).1).grade = (Y.st.ord.entry i).grade := e.eo_grade io
  have hselS : i ∈ Weak.selSet P Y.st := by
    unfold Weak.sel at hsel
    split_ifs at hsel with hf
    · exact (Set.Finite.mem_toFinset hf).1 hsel
    · simp at hsel
  refine ⟨(e.eo io).1, ?_, hg, ?_, hbk⟩
  · unfold Weak.sel
    simp only [hfin, ↓reduceDIte, Set.Finite.mem_toFinset]
    show P'.a Y'.st.k ≤ _ ∧ _ < P'.b Y'.st.k
    rw [ha, hb, hk, hg]
    exact hselS
  · unfold boxG ctxG
    rw [hbk, hk, ha, hreach, hctx]

theorem Pr_b (F : RuleFam) (γ : ℝ) (ω ω' : Disorder) : (F.Pr γ ω').b = (F.Pr γ ω).b := by
  unfold RuleFam.Pr RT.withRq Params.b; rfl

theorem Pr_reach (F : RuleFam) (γ : ℝ) (ω ω' : Disorder) (k : ℕ) :
    reach F.bp (F.Pr γ ω') k = reach F.bp (F.Pr γ ω) k := by
  unfold RuleFam.Pr RT.withRq reach; rfl

end QPEXB
