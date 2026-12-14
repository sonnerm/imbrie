import imbrie.QATailBoundary
import imbrie.QATailOperators
import imbrie.QATailPort
import imbrie.QATailHostInfo

/-! # Crossing at a genuine ancestor or the initially selected shell -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX

namespace QATail
variable {F : QPRun.RuleFam} {γ : ℝ} {L : ℕ}
  {ω : Disorder} {j : ℕ} {i : (QPT2Cover.St F γ ω L j).ord.idx} {q : List ℕ} {σ : QPBXT.SInfo L}
local notation "T₀" => QPBXY.rootT F γ L ω j i
variable {t : ShellIx (QPT2Cover.St F γ ω L j).aIdx} {τ : QPBXTC.CLEx L}
  {cut : QPBXM.Note L → Bool} {fs : List (QFClsTrS.Frame L)}
variable {a b : ℕ} {p : List ℕ}
local notation "Y₀" => QPT2Cover.St F γ ω L j
local notation "K₀" => strip (QPT2Cover.St F γ ω L j) a b
variable {c : ℝ} {n : ℕ} {s : QPBXTC.CLEx L} {S : Finset (Fin L)} {z w : Config L}
    {T : Fin n → Finset (Fin L)} {u v : Fin n → Config L} {as : Fin n → QPBXTC.CLEx L}
local notation "Z₀" => QRM7.zcells F γ L ω j i
local notation "M₀" => QRL6V2C.nodeCells (QPBXY.rootT F γ L ω j i) (QUY1Tree.rootCell (QPT2Cover.St F γ ω L j))
local notation "E₀" => QPBXTCLink.rootE F γ L ω j i
variable {ν : QPBXT.SInfo L} {κ : Config L → Config L → ℝ} {nums : Fin n → QPBXTC.NumD L}
local notation "A₀" => QPBXTC.CLEx.shell ν c κ S z w s n nums T u v as

theorem shell_shape {R : Seed.Rel L} {y : QUBxTree.AT} {sh : Fin n → QPBXTC.CEx L} {pr : QPBXTC.CEx L}
    (h : Aligned R y (.shell ν c κ pr n nums sh)) (hl : Live y) :
    ∃ d iv x ys cs t, y = .gcons d iv x ys cs t ∧ Seed.TFC R cs (List.ofFn sh) := by
  rcases h with h|⟨_,h⟩
  · cases h
    exact False.elim (leaf_dead hl)
  · cases h with
    | cons _ hcs _ => exact ⟨_,_,_,_,_,_,rfl,hcs⟩

theorem port_coef {y : QUBxTree.AT} {R : Seed.Rel L} {sh : Fin n → QPBXTC.CEx L} {k : Fin n}
    (hp : QUY1Tree.sub T₀ (p ++ [1]) = some y) (h : Seed.TFC R y (List.ofFn sh)) :
    QRM7.QCurrentTail.CoefficientAt T₀ (port p k.val) := by
  obtain ⟨w,hw,hc⟩ := connector_at h k
  refine ⟨w,?_,hc.coef⟩
  have he : port p k.val = (p ++ [1]) ++ (List.replicate k.val 1 ++ [0]) := by
    simp only [port, List.append_assoc, List.cons_append, List.nil_append]
  rw [he,QUY1Tree.sub_append,hp,Option.bind_some,hw]

theorem Boundary.host_cross (d : Boundary F γ ω L j i t τ σ q a b)
    (hq : q = steps fs ++ p) (hv : QFClsTrS.plugAll fs A₀ ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC cut) E₀)
    (hz : QPBXTC.CLEx.lEvalC A₀ ≠ 0)
    (before : b ∉ M₀ (steps fs) → QFClsPin.BlkD K₀ (QPBXTC.CLEx.lEvalC A₀))
    (pr : a ∈ Z₀ (steps fs ++ [0]) → b ∈ Z₀ (steps fs ++ [0]) → QFClsPin.dph K₀ (QPBXTC.CLEx.lEvalC s) = 0)
    (cn : ∀ k : Fin n, a ∈ Z₀ (port (steps fs) k.val) → b ∈ Z₀ (port (steps fs) k.val) →
      QFClsPin.dph K₀ (QPBXTC.CLEx.lEvalC (as k)) = 0) :
    Pass Y₀ a b (M₀ (steps fs)) (QPBXTC.CLEx.lEvalC A₀) := by
  refine ⟨before,?_⟩
  obtain ⟨y,hy,he,hl⟩ := d.toTrail.aligned hq hv
  rw [QPBXTC.CLEx.lforgetC] at he
  obtain ⟨clk,iv,x,ys,cs,g,rfl,hcs⟩ := shell_shape he hl
  have h1 := QRL6V2CLink.sub_snoc (i := 1) hy rfl
  obtain ⟨_,hu,host⟩ := d.toTrail.host hq hv (by rw [QPBXTC.CLEx.lforgetC])
  have hp := host.ports d.legal d.fail.1 hu
  have hvalid := Valid.path (valid hv)
  have hc := clean hvalid (by simp only [QPBXTC.CLEx.lforgetC,Plain])
  have hsubs := subs hvalid
  have co := (host.cost d.legal d.fail.1 hu).1
  rw [fork_cells hy hcs]
  intro ha hb
  refine shell_cross (R := Z₀ (steps fs ++ [0]))
    (D := fun k : Fin n => Z₀ (port (steps fs) k.val)) hz
    (QRM7.QCurrentTail.actual_coefficient_interval d.legal d.fail.1 co) ?_ ?_ pr cn ha hb
  · intro k
    exact QRM7.QCurrentTail.actual_coefficient_interval d.legal d.fail.1 (port_coef (k := k) h1 hcs)
  · rw [QPBXTC.CLEx.lforgetC,Ports] at hp
    obtain ⟨rfl,hT⟩ := hc
    apply hp cut s as z w hsubs.1 hsubs.2
    simpa only [QPBXTC.CLEx.lEvalC,hT,QRM7.w8_cmp_empty] using hz

end QATail
