import imbrie.QATailUnary
import imbrie.QATailHostLift
import imbrie.QATailWordGenerator

/-! # Transport from the chosen principal to any enclosing coefficient -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX

namespace QATail
variable {F : QPRun.RuleFam} {γ : ℝ} {L : ℕ} {ω : Disorder} {j : ℕ}
  {i : (QPT2Cover.St F γ ω L j).ord.idx} {q : List ℕ} {σ : QPBXT.SInfo L}
  {t : ShellIx (QPT2Cover.St F γ ω L j).aIdx} {τ : QPBXTC.CLEx L}
  {cut : QPBXM.Note L → Bool} {fs : List (QFClsTrS.Frame L)} {N : QPBXTC.CLEx L}
  {a b : ℕ} {p : List ℕ} {after : List (QFClsTrS.Frame L)}

theorem Boundary.track_eq {f : QFClsTrS.Frame L} (d : Boundary F γ ω L j i t τ σ q a b)
    (hq : q = steps fs ++ (offset f ++ p))
    (hv : QFClsTrS.plugAll fs (f.plug N) ∈
      QPBXTC.labelingsC (QPBXTC.stdPlanC cut) (QPBXTCLink.rootE F γ L ω j i)) :
    region (QPBXY.rootT F γ L ω j i) (QUY1Tree.rootCell (QPT2Cover.St F γ ω L j))
        (steps fs ++ offset f) (QPBXTC.CLEx.lforgetC N) =
      track (QPBXY.rootT F γ L ω j i) (QUY1Tree.rootCell (QPT2Cover.St F γ ω L j))
        (steps fs ++ offset f) f := by
  obtain ⟨_,hx,he,hl⟩ := d.toTrail.aligned hq hv
  have eq : steps (fs ++ [f]) = steps fs ++ offset f := by
    simp only [steps, List.map_append, List.map_cons, List.map_nil, List.flatten_append,
      List.flatten_cons, List.flatten_nil, List.append_nil]
  have hp : q = steps (fs ++ [f]) ++ p := by rw [eq,List.append_assoc,hq]
  have hs : QFClsTrS.plugAll (fs ++ [f]) N ∈
      QPBXTC.labelingsC (QPBXTC.stdPlanC cut) (QPBXTCLink.rootE F γ L ω j i) := by
    rw [plug_append]
    exact hv
  obtain ⟨_,hy,_,hh⟩ := d.toTrail.aligned hp hs
  rw [eq,QUY1Tree.sub_append,hx,Option.bind_some] at hy
  exact track_child he hl hy hh

theorem clock_info (hr : QPClsWin.rootInfo N = some σ) : clock (QPBXTC.CLEx.lforgetC N) = σ.clock := by
  cases N <;> simp only [QPClsWin.rootInfo,reduceCtorEq,Option.some.injEq] at hr
  subst σ
  rfl

theorem Boundary.lift (d : Boundary F γ ω L j i t τ σ q a b)
    (hr : QPClsWin.rootInfo N = some σ) (hd : QFClsPin.BlkD (strip (QPT2Cover.St F γ ω L j) a b) (QPBXTC.CLEx.lEvalC N))
    (hq : q = steps fs ++ steps after)
    (hv : QFClsTrS.plugAll fs (QFClsTrS.plugAll after N) ∈
      QPBXTC.labelingsC (QPBXTC.stdPlanC cut) (QPBXTCLink.rootE F γ L ω j i))
    (hz : QPBXTC.CLEx.lEvalC (QFClsTrS.plugAll after N) ≠ 0) :
    Pass (QPT2Cover.St F γ ω L j) a b
      (region (QPBXY.rootT F γ L ω j i) (QUY1Tree.rootCell (QPT2Cover.St F γ ω L j))
        (steps fs) (QPBXTC.CLEx.lforgetC (QFClsTrS.plugAll after N)))
      (QPBXTC.CLEx.lEvalC (QFClsTrS.plugAll after N)) := by
  induction after generalizing fs with
  | nil =>
    have h : q = steps fs := by
      simpa only [steps, List.map_nil, List.flatten_nil, List.append_nil] using hq
    cases N <;> simp only [QPClsWin.rootInfo,reduceCtorEq,Option.some.injEq] at hr
    exact d.start h hv hz hd
  | cons f l ih =>
    rw [steps_cons] at hq
    rw [QFClsTrS.plugAll] at hv hz ⊢
    have hc := clock_info hr
    have eq : steps (fs ++ [f]) = steps fs ++ offset f := by
      simp only [steps, List.map_append, List.map_cons, List.map_nil, List.flatten_append,
        List.flatten_cons, List.flatten_nil, List.append_nil]
    have hp : q = steps (fs ++ [f]) ++ steps l := by rw [eq,List.append_assoc,hq]
    have hs : QFClsTrS.plugAll (fs ++ [f]) (QFClsTrS.plugAll l N) ∈
        QPBXTC.labelingsC (QPBXTC.stdPlanC cut) (QPBXTCLink.rootE F γ L ω j i) := by
      rw [plug_append]
      exact hv
    have hi := ih hp hs (fun h => hz (QFClsAudit2.zeroTransport [f] h))
    rw [eq,d.track_eq hq hv] at hi
    cases f with
    | un => exact d.unary hq hv hc hi
    | wseed => exact d.wseed hq hv hz hc hi
    | wgen _ _ _ _ _ _ _ _ _ _ k =>
      have he : q = slot (steps fs) k.val ++ steps l := by
        simpa only [slot,offset,List.append_assoc] using hq
      exact d.wgen he hv hz hc hi
    | sprin => exact d.sprin (p := steps l) hq hv hz hi
    | sconn _ _ _ _ _ _ _ _ _ _ _ _ _ k =>
      have he : q = port (steps fs) k.val ++ steps l := by
        simpa only [port,offset,List.append_assoc] using hq
      exact d.sconn he hv hz hc hi

end QATail
