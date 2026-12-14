import imbrie.QATailLow
import imbrie.QATailFrames

/-! # Block diagonality of the sibling seed on a path through a generator -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.RP

namespace QATail.Seed
variable {F : QPRun.RuleFam} {γ C θ0 β' : ℝ} {Kc : Count.Consts} {L : ℕ} {K : Finset (Fin L)}
  {ω : Disorder} {j : ℕ} {c m : ℕ}

def Bounds (d : ℕ → Op L) : QUBxTree.AT → QPBXTC.CEx L → Prop
  | .word k .., .word _ _ _ sh => ∀ r, ∃ n < k, Timed d n (sh r)
  | _, _ => True

theorem shells (F : QPRun.RuleFam) (γ : ℝ) (ω : ImbrieModel.Disorder) (L n : ℕ)
    (a : Weak.AccIx (F.Pr γ ω) (QPT2Cover.St F γ ω L n)) :
    ∃ s < (QPT2Cover.St F γ ω L n).k,
      Timed (turn F γ ω L) s (QPBXTC.cshellEx (F.Pr γ ω) n (QPBXTC.texCAt F γ ω L n) a) := by
  have hk : (QPT2Cover.St F γ ω L n).k = 1 + n := runStW_clock _ _ _ _ _ _ n
  have hr := at_run F γ ω L n
  exact ⟨n, by omega, le_rfl, hr.ord _, fun _ => hr.atom _⟩

theorem Born.bounds {t : QUBxTree.AT} {e : QPBXTC.CEx L} (hw : Born F γ ω L j c m K t e) :
    Bounds (turn F γ ω L) t e := by
  cases hw with
  | @ord n _ w => exact fun r => shells F γ _ L n (w.2.1.2 r)
  | @pend n _ w _ => exact fun r => shells F γ _ L n (w.shells r)
  | @zero n _ z => exact fun r => shells F γ _ L n (z.shells r)

theorem block {W : Finset (Fin L)} {A : Op L}
    (hA : MFI.SupportedOn W A) (hK : Disjoint K W) : QFClsPin.BlkD K A := by
  rw [QFClsPin.blkD_iff_entries]
  intro u v huv
  by_contra hn
  apply huv
  intro x hx
  have hh : x ∉ W := fun h => Finset.disjoint_left.mp hK hx h
  by_contra hne
  exact hn (HeavyTail.apply_eq_zero_of_commute_z A x (hA x hh (pauli 2)).symm u v hne)

variable {d x b : ℕ} {sk : QUBxTree.SK} {iv : Finset ℕ} {ys gs : QUBxTree.AT}
    {a : ℝ} {s : QPBXTC.CEx L} {sh : Fin b → QPBXTC.CEx L}

theorem Born.in_generator {fs : List (QFClsTrS.Frame L)} {N : QPBXTC.CLEx L} {r : Fin b}
    (hw : Born F γ ω L j c m K (.word d sk iv x ys gs) (.word a s b sh))
    (hpath : QPBXTC.CLEx.lforgetC (QFClsTrS.plugAll fs N) = sh r) :
    clock (QPBXTC.CLEx.lforgetC N) < d := by
  obtain ⟨n, hn, ht⟩ := hw.bounds r
  rw [← hpath] at ht
  exact lt_of_le_of_lt (along ht).1 hn

theorem Born.seed_block {fs : List (QFClsTrS.Frame L)} {N : QPBXTC.CLEx L} {r : Fin b}
    (hw : Born F γ ω L j c m K (.word d sk iv x ys gs) (.word a s b sh))
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hω : AJGood.UnitBox ω) (hm : m ≤ (F.Pr γ ω).a (c+1))
    (hpath : QPBXTC.CLEx.lforgetC (QFClsTrS.plugAll fs N) = sh r)
    (hc : clock (QPBXTC.CLEx.lforgetC N) = c)
    (hsmall : ys.mass < m) {cut : QPBXM.Note L → Bool} {u : QPBXTC.CLEx L}
    (hu : u ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC cut) s) : QFClsPin.BlkD K (QPBXTC.CLEx.lEvalC u) := by
  have hcd := hw.in_generator hpath
  rw [hc] at hcd
  obtain ⟨W, hW, hd⟩ := hw.small h hω hm hcd hsmall
  exact block (hW cut _ hu) hd

end QATail.Seed
