import imbrie.QAGaugeTrackMotion
import imbrie.QAGaugeStart

/-! # A choice of initial marks

Bare terms meeting the distinguished core are reserved for that core.
A field at the distinguished free site is shifted exactly. So are terms
whose sites miss the whole affected set. All other picked terms incur
their bare motion once.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL ImbrieModel PX PX.PW PX.RS
namespace QAGauge.Track

variable {L : ℕ} {Z : GState L} {G K : Finset (Fin L)} {Q : Finset ℤ} {o : QPBXTCCertP.OwnW}
  {x y : QPT2Cat.crd Q → ℝ} {src : Fin L ⊕ Fin (L+1)}

def Reads (K : Finset (Fin L)) (f : Config L → ℝ) :=
  ∀ u v, (∀ i ∈ K, u i = v i) → f u = f v

theorem Reads.mono {f : Config L → ℝ} (h : Reads K f) (hs : K ⊆ G) : Reads G f :=
  fun u v huv => h u v (fun i hi => huv i (hs hi))

theorem Reads.zero (K : Finset (Fin L)) : Reads K 0 := fun _ _ _ => rfl

theorem Reads.sum {ι : Type*} {s : Finset ι} {f : ι → Config L → ℝ} (h : ∀ i ∈ s, Reads K (f i)) :
    Reads K (∑ i ∈ s, f i) := by
  intro u v huv
  rw [Finset.sum_apply,Finset.sum_apply]
  exact Finset.sum_congr rfl fun i hi => h i hi u v huv

theorem Reads.supported {f : Config L → ℝ} (h : Reads K f) :
    MFI.SupportedOn K (shiftOp f) :=
  PX.diag_supported_of_reads _ fun u v huv => by rw [h u v huv]

def ownCore (L : ℕ) : QPBXTCCertP.OwnW → Finset (Fin L)
  | .core b => clip L b.B
  | .free _ => ∅

def outside (G : Finset (Fin L)) (o : QPBXTCCertP.OwnW) :=
  Gᶜ ∪ Finset.univ.filter fun i : Fin L => o = .free (i.val : ℤ)

def fieldAt (o : QPBXTCCertP.OwnW) (src : Fin L ⊕ Fin (L+1)) :=
  ∃ s, o = .free s ∧ QFEtStart.bareC src = (s,0)

def quiet (G : Finset (Fin L)) (o : QPBXTCCertP.OwnW) (src : Fin L ⊕ Fin (L+1)) :=
  Disjoint (bareSites src) G ∨ fieldAt o src

theorem quiet_sub (h : quiet G o src) : bareSites src ⊆ outside G o := by
  intro i hi
  rcases h with hd | ⟨s,ho,hf⟩
  · exact Finset.mem_union_left _ (Finset.mem_compl.2 (Finset.disjoint_left.1 hd hi))
  · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _,?_⟩)
    have hh := bare_at src i hi
    rw [hf] at hh
    rcases hh with h | ⟨h,-⟩
    · exact ho.trans (congrArg QPBXTCCertP.OwnW.free h)
    · exact False.elim ((by decide : (0 : Fin 3) ≠ 2) h)

def movement (x y : QPT2Cat.crd Q → ℝ) (src : Fin L ⊕ Fin (L+1)) (u : Config L) :=
  (sampleVal Q y (QFEtStart.bareC src) - sampleVal Q x (QFEtStart.bareC src)) * spinFactor u src

theorem movement_eq :
    shiftOp (movement x y src) = bareTerm (QPT2Cat.ofSample Q y) 0 src - bareTerm (QPT2Cat.ofSample Q x) 0 src := by
  rw [bare_sample,bare_sample,Matrix.diagonal_sub,shiftOp]
  congr 1
  funext u
  simp [movement,sub_mul]

def atStart (Z : GState L) (G : Finset (Fin L)) (o : QPBXTCCertP.OwnW) (x y : QPT2Cat.crd Q → ℝ) : Track Z where
  pick i := ∃ src, (Z.st.atom i).kind = .bare src ∧ Disjoint (bareSites src) (ownCore L o)
  mark i := match (Z.st.atom i).kind with
    | .bare src => if quiet G o src then movement x y src else 0
    | _ => 0

theorem atStart_nonPos : (atStart Z G o x y).NonPos := by
  rintro i ⟨src,hs,-⟩ ⟨_,_,_,_,hp⟩
  cases hs.symm.trans hp

theorem atStart_pick {i : Z.st.aIdx} (hi : (Z.st.atom i).kind = .bare src) :
    (atStart Z G o x y).pick i ↔ Disjoint (bareSites src) (ownCore L o) := by
  simp only [atStart,hi,AtomKind.bare.injEq,exists_eq_left']

theorem atStart_mark {i : Z.st.aIdx} (hi : (Z.st.atom i).kind = .bare src) :
    (atStart Z G o x y).mark i = if quiet G o src then movement x y src else 0 := by
  simp [atStart,hi]

theorem atStart_reads {i : Z.st.aIdx} (hi : (Z.st.atom i).kind = .bare src) :
    Reads (bareSites src) ((atStart Z G o x y).piece i) ∧
    Reads (outside G o) ((atStart Z G o x y).piece i) := by
  unfold piece
  rw [atStart_mark hi]
  split
  · split
    next h =>
      have hr : Reads (bareSites src) (movement x y src) :=
        fun u v huv => by unfold movement; rw [spinFactor_congr u v src huv]
      exact ⟨hr,hr.mono (quiet_sub h)⟩
    · exact ⟨Reads.zero _,Reads.zero _⟩
  · exact ⟨Reads.zero _,Reads.zero _⟩

theorem atStart_noCharge {Z' : GState L} {i : Z.st.aIdx} (E : I1RLDefs.LocIso (QUNear.UL L) Z Z')
    (hx : I1RLRun.BareOK (QPT2Cat.ofSample Q x) 0 Z) (hy : I1RLRun.BareOK (QPT2Cat.ofSample Q y) 0 Z')
    (hi : (Z.st.atom i).kind = .bare src) (hq : quiet G o src) :
    (atStart Z G o x y).debit E i = 0 := by
  unfold debit residual
  rw [atStart_mark hi,ite_eq_left hq,movement_eq,hx i _ hi,hy _ _ (QFEgLd.kind_eaU_bare E hi),
    sub_self,norm_zero,ite_self]

end QAGauge.Track
