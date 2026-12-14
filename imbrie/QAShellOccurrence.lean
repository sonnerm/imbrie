import imbrie.QRL6A

/-!
# Selection brackets and windows at every shell occurrence

The invariant on the expression already covers every shell. Extract it
at an occurrence before tagging rows. This applies even when all of the
shell's rows are dropped during the expansion.
-/

set_option autoImplicit false
noncomputable section
open ImbrieModel PX QRL6A

namespace QAShellOccurrence

variable {L : ℕ}

theorem extract (R : QPBXT.SInfo L → Prop) {e : QPBXTC.CEx L} {p q : List ℕ} {σ : QPBXT.SInfo L}
    (hs : QRL6.ShO e p q σ) : QPBXTCRows.CWin R e → R σ :=
  @QRL6.ShO.rec L (fun e _ _ σ _ => QPBXTCRows.CWin R e → R σ)
    (fun l _ _ σ _ => (∀ s ∈ l, QPBXTCRows.CWin R s) → R σ)
    (fun l _ _ σ _ => (∀ s ∈ l, QPBXTCRows.CWin R s) → R σ)
    (fun _ ih h => ih h) (fun _ ih h => ih h)
    (fun _ ih h => ih h) (fun _ ih h => ih h)
    (fun _ ih h => ih h.1)
    (fun _ ih h => ih (by
      intro s hs
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hs
      exact h.2 k))
    (fun h => (h _ (List.mem_cons_self ..)).1)
    (fun _ ih h => ih (h _ (List.mem_cons_self ..)).2.1)
    (fun _ ih h => ih (by
      intro s hs
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hs
      exact (h _ (List.mem_cons_self ..)).2.2 k))
    (fun _ ih h => ih (fun s hs => h s (List.mem_cons_of_mem _ hs)))
    (fun _ ih h => ih (h _ (List.mem_cons_self ..)))
    (fun _ ih h => ih (fun s hs => h s (List.mem_cons_of_mem _ hs)))
    _ _ _ _ hs

theorem sow {F : QPRun.RuleFam} {γ C θ0 β' : ℝ} {K : Count.Consts} {ω : Disorder}
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hω : AJGood.UnitBox ω) (hc : (F.Pr γ ω).Cph = 183)
    {j : ℕ} {i : (QPT2Cover.St F γ ω L j).ord.idx} {q : List ℕ} {σ : QPBXT.SInfo L}
    (hs : QRL6.ShO (QPBXTCLink.rootE F γ L ω j i) [] q σ) : SOW (F.P γ).a σ :=
  extract (SOW (F.P γ).a) hs
    ((cgw_texCAt h hω (SH.withRq_valid F.bp h.valid) hc L j).ord i)

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ} {ω : Disorder}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar

theorem sow_F3g (hγ : (F₀).InRange γ) (hω : AJGood.UnitBox ω)
    {j : ℕ} {i : (QPT2Cover.St F₀ γ ω L j).ord.idx} {q : List ℕ} {σ : QPBXT.SInfo L}
    (hs : QRL6.ShO (QPBXTCLink.rootE F₀ γ L ω j i) [] q σ) : SOW QPConstEx.aT σ :=
  sow (QUDRFin.legal_F3g P QUConst.qStar hγ) hω
    (QPBXBitsInv.F3_Cphg (Crec := Crec) (P := P) (q := QUConst.qStar) γ ω) hs

end QAShellOccurrence
