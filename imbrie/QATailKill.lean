import imbrie.QATailWord

/-! # All frame conditions for transporting a vanishing dephasing through an interior site -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX

namespace QATail
variable {F : QPRun.RuleFam} {γ : ℝ} {L : ℕ}
  {ω : Disorder} {j : ℕ} {i : (QPT2Cover.St F γ ω L j).ord.idx} {q : List ℕ} {σ : QPBXT.SInfo L}
  {t : ShellIx (QPT2Cover.St F γ ω L j).aIdx} {τ : QPBXTC.CLEx L} {K : Finset (Fin L)}
  {cut : QPBXM.Note L → Bool} {fs : List (QFClsTrS.Frame L)} {N : QPBXTC.CLEx L}

theorem plug_append (l r : List (QFClsTrS.Frame L)) (a : QPBXTC.CLEx L) :
    QFClsTrS.plugAll (l ++ r) a = QFClsTrS.plugAll l (QFClsTrS.plugAll r a) := by
  induction l with
  | nil => rfl
  | cons f l ih => simp only [List.cons_append, QFClsTrS.plugAll, ih]

theorem steps_append (l r : List (QFClsTrS.Frame L)) :
    steps (l ++ r) = steps l ++ steps r := by
  simp only [steps, List.map_append, List.flatten_append]

theorem steps_cons (f : QFClsTrS.Frame L) (l : List (QFClsTrS.Frame L)) :
    steps (f :: l) = offset f ++ steps l :=
  rfl

theorem Trail.kill (d : Trail F γ ω L j i t τ σ q K) (hq : q = steps fs)
    (hv : QFClsTrS.plugAll fs N ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC cut) (QPBXTCLink.rootE F γ L ω j i))
    (hc : clock (QPBXTC.CLEx.lforgetC N) = σ.clock) : ∀ f ∈ fs, QFClsTrS.FrameKill K f := by
  intro f hf
  cases f with
  | un u s z w =>
    have ht : Timed (turn F γ ω L) j (QPBXTC.CLEx.lforgetC (QFClsTrS.plugAll fs N)) := by
      rw [forget _ _ _ hv]
      exact (at_run F γ ω L j).ord i
    exact unary ht hc (inside_block d.legal d.fail d.nopre d.inside) hf
  | wseed =>
    obtain ⟨l,r,rfl⟩ := List.append_of_mem hf
    rw [steps_append,steps_cons] at hq
    rw [plug_append,QFClsTrS.plugAll,QFClsTrS.Frame.plug] at hv
    exact d.wseed hq hv hc
  | wgen _ _ _ _ _ _ _ _ _ _ k =>
    obtain ⟨l,r,rfl⟩ := List.append_of_mem hf
    rw [steps_append,steps_cons] at hq
    rw [plug_append,QFClsTrS.plugAll,QFClsTrS.Frame.plug] at hv
    have he : q = slot (steps l) k.val ++ steps r := by
      simpa only [slot,offset,List.append_assoc] using hq
    exact d.wgen he hv hc
  | sprin | sconn => trivial

end QATail
