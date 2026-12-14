import imbrie.QAShellPaid
import imbrie.QAEncoderLocal
import imbrie.QAEncoderWidthRun

/-! # Supplying the pass from the monitored records of the run -/
set_option autoImplicit false
noncomputable section
open scoped Classical NNReal
open PX PX.PW

namespace QAShell
variable {L j N : ℕ} {κ : Type} {W : ℝ} {S : Finset κ}
  {φ : κ → Fin L → ℝ} {dv : κ → ℝ} {V K : Finset (Fin L)} {T : QUNv.TwoRun L}
  {P P' : Params} {Y Z : GState L}

variable {e : I1RLDefs.LocIso (QUNear.UL L) (T.rA j).Y (T.rB j).Y} {ρ : ℝ≥0}
  {tb : κ → (T.rA j).Y.st.aIdx → ℝ}

theorem input_of_local
    (h : Tiny T.W.P.ε) (hP : T.W.P.Valid) (h4 : J4 T.W.P (T.rA j).Y.st)
    (hB : T.W.P.B = 162) (hp : T.W.P.ε ≤ QPConstEx.ePre ρ)
    (hw : W ≤ QADual.reserve (4/T.W.P.ε) T.W.P.ε j) (h0 : 0 ≤ W)
    (hd : ∀ c, 0 ≤ dv c) (hs : QAGauge.Budget.Spatial T.W.P.ε S φ dv)
    (hm : QAGauge.Monitor K W T.W.P.ε 157 S φ dv tb e)
    (hb : I1RPShell.Book (T.rA j).Y) (hz : QUSv.ZInv K (T.rA j).Y.st) (hz' : QUSv.ZInv K (T.rB j).Y.st)
    (hW : WidthsOn T j e V ρ T.W.P.ε S φ dv)
    (hl : LocalBound T j K V e W S φ dv ρ)
    (a : QULocNF.AccN T.W.P (T.rA j).Y.st (QUNv.lF T.W.P (T.rA j).Y)) (hv : InPass T.W.P (T.rA j).Y V a)
    (hn : QPConstEx.aT (j+1) ≤ ((T.rA j).Y.st.ord.entry a.1.1).grade) :
    Input T.W.P T.W'.P (T.rA j).Y (T.rB j).Y e W S φ dv a := by
  let i := a.1.1
  have ht : a.1.2 ∈ Weak.shells (T.rA j).Y.st i :=
    (Finset.mem_filter.mp ((I1JNat.mem_accSet T.W.P (T.rA j).Y.st (QUNv.lF T.W.P (T.rA j).Y) a.1).mp a.2).2).1
  obtain ⟨hr,hu⟩ := hl a hv
  have ho : (T.rA j).Y.st.part.phys ((T.rA j).Y.st.ord.entry i).book ⊆ V :=
    ((T.rA j).Y.st.part.phys_mono (QUTreeWord.book_sub_tBook (T.rA j).Y.st i a.1.2)).trans hv
  have ho' : (T.rA j).Y.st.part.phys ((T.rA j).Y.st.ord.entry i).book ⊆ K :=
    (QULocShell.book_sub_recClos (T.rA j).Y i).trans hr.inside
  have hx : (T.rB j).Y.st.part.phys ((T.rB j).Y.st.ord.entry (QUNear.eoU e i)).book =
      (T.rA j).Y.st.part.phys ((T.rA j).Y.st.ord.entry i).book :=
    e.eo_book ⟨i,Finset.subset_univ _⟩
  exact ⟨hu.both h hP h4 hB hp hn hw h0 hd hs hm hb ht hr, ⟨_,_,hW i ho,hu⟩,
    hz.ordIn i ho', hz'.ordIn (QUNear.eoU e i) (hx.symm ▸ ho')⟩

end QAShell
