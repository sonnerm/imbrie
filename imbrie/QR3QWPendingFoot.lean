import imbrie.QR3QWLowStay
import imbrie.QR3PCells
import imbrie.QPBXEncF
import imbrie.QPBXEncFChkFix
import imbrie.QPBXEncFRun
import imbrie.QPBXRec
import imbrie.QPBXTerms
import imbrie.QPCodexCellRule
import imbrie.QPRaise

/-! A low-stay pending operator has no changeable site in this pass's new
cells. This concerns the full pending operator, not its descendants. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MBL ImbrieModel PX.RS QPBXEncF QPBXEncFChk QPRaise
open QPCodex.CellRule QPBXT
namespace QR3P.PendingFoot
variable {L : ℕ}

theorem sites_ndS_sub_support (U : Finset ℤ) (X : Op L) (S : Finset (Fin L))
    (hS : MFI.SupportedOn S X) : sites L (U ∩ ndS X) ⊆ S := by
  intro x hx
  have hnd : (x.val : ℤ) ∈ ndS X := (Finset.mem_inter.mp (Finset.mem_filter.mp hx).2).2
  obtain ⟨y, hy, he⟩ := QPBXBitsGeo.mem_img'.mp hnd
  have hxy : y = x := Fin.ext (by exact_mod_cast he)
  subst y
  obtain ⟨u, v, huv, hne⟩ := (Finset.mem_filter.mp hy).2
  by_contra hout
  exact huv (LLAStep.supported_entry_zero hS hout hne)

variable {Crec : QRPC.ConstRec}
variable {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ} {ω : Disorder}
local notation "F" => QXFinal3.F3g Crec P q

theorem pending_footprint_runs_empty (hγ : (QXFinal3.F3g Crec P q).InRange γ)
    (hω : AJGood.UnitBox ω) (s : ℕ)
    (a : (passZ (QXFinal3.F3g Crec P q) γ ω L s).st.pend.idx)
    (ha : QCInv.LowStay ((F).Pr γ ω) (passZ F γ ω L s) (births ((F).logAt γ ω L (s + 1))) a)
    (U : Finset ℤ) :
    runsMeet (newCells F γ ω L s)
      (sites L (U ∩ ndS ((passZ F γ ω L s).st.pend.entry a).op)) = ∅ := by
  by_cases hn : ((passZ F γ ω L s).st.pend.entry a).op = 0
  · simp [hn, ndS, img, sites, runsMeet]
  · have hs := ((QPCI.passZ_interWF (QXFinal.legal_X P.densityBound hγ) hω L s).j2.pend a).1
    exact QR3P.LowStay.runsMeet_eq_empty hγ hω s a ha hn _ (sites_ndS_sub_support U _ _ hs)

/-- Rule 3′ selects no cells at a matched single opaque leaf with this value. -/
theorem matched_opaque_cells_empty (hγ : (QXFinal3.F3g Crec P q).InRange γ)
    (hω : AJGood.UnitBox ω) (s : ℕ)
    (a : (passZ (QXFinal3.F3g Crec P q) γ ω L s).st.pend.idx)
    (ha : QCInv.LowStay ((F).Pr γ ω) (passZ F γ ω L s) (births ((F).logAt γ ω L (s + 1))) a)
    (U : Finset ℤ) (clk : List ℕ → Option ℕ) (τ : LEx L) (pos : List ℕ) (e : TEx L)
    (hp : QPBXEncG.atP τ pos = some (.opq e))
    (hc : clk pos = some s)
    (he : TEx.teval e = ((passZ F γ ω L s).st.pend.entry a).op) :
    QR3P.cells3P clk (newCells F γ ω L) U τ pos = ∅ := by
  simp only [QR3P.cells3P, hc, QR3P.locAt, hp, Option.map_some, Option.getD_some, QR3P.loc, he]
  exact pending_footprint_runs_empty hγ hω s a ha U

/-- An opaque value carried through unary nodes with empty slots. -/
inductive Carry (e : TEx L) : LEx L → Prop where
  | leaf : Carry e (.opq e)
  | step {b : LEx L} (h : Carry e b) (k) (z z' : Config L) :
      Carry e (.un k ∅ z z' b)

theorem Carry.loc_eq {e : TEx L} {b : LEx L} (h : Carry e b) (U : Finset ℤ) :
    QR3P.loc U b = U ∩ ndS (TEx.teval e) := by
  induction h with
  | leaf => rfl
  | step _ _ _ _ ih => simpa only [QR3P.loc, QPBXBitsGeo.img_empty, empty_union] using ih

/-- At the clock of the pending record, an unslotted carry chain enclosing its
opaque value selects no 3′ cell. This includes the rotation position itself. -/
theorem matched_carry_cells_empty (hγ : (QXFinal3.F3g Crec P q).InRange γ)
    (hω : AJGood.UnitBox ω) (s : ℕ)
    (a : (passZ (QXFinal3.F3g Crec P q) γ ω L s).st.pend.idx)
    (ha : QCInv.LowStay ((F).Pr γ ω) (passZ F γ ω L s) (births ((F).logAt γ ω L (s + 1))) a)
    (U : Finset ℤ) (clk : List ℕ → Option ℕ) (τ : LEx L) (pos : List ℕ)
    {e : TEx L} {b : LEx L} (hp : QPBXEncG.atP τ pos = some b) (hb : Carry e b)
    (hc : clk pos = some s)
    (he : TEx.teval e = ((passZ F γ ω L s).st.pend.entry a).op) :
    QR3P.cells3P clk (newCells F γ ω L) U τ pos = ∅ := by
  simp only [QR3P.cells3P, hc, QR3P.locAt_of hp, hb.loc_eq, he]
  exact pending_footprint_runs_empty hγ hω s a ha U

end QR3P.PendingFoot
