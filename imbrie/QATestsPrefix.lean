import imbrie.QRCutInvRoster
import imbrie.QULaRoster
import imbrie.QUSupStart
import imbrie.I1ZRoster
import imbrie.I1ZDefs
import imbrie.I1YRoster

set_option autoImplicit false

noncomputable section

namespace QATests

open ImbrieModel PX PX.SB PX.FC
open Birth.Geometry (Ival)
open I1ZRoster I1ZDefs I1YRoster QRCSD.Tgt

variable {L : ℕ}

/-- Every positive-depth bracket contains at least one hard letter. -/
def HasGenerator (m : ℤ → Bool) (x : RT L) : Prop :=
  x.deg = 1 ∨ ∃ y : ℤ, x.visit.lo ≤ y ∧ y ≤ x.visit.hi ∧ m (0+y) = true

theorem generator_layer {m : ℤ → Bool} {gs : List (RT L)} {x : RT L}
    (hg : HPL (fun y => m (0+y) = true) gs) (hx : HasGenerator m x) (k : ℕ) :
    ∀ z ∈ rLayer gs [x] k, HasGenerator m z := by
  cases k with
  | zero =>
    intro z hz
    exact List.mem_singleton.mp hz ▸ hx
  | succ k =>
    intro z hz
    obtain ⟨g,hg',hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨y,_,hz⟩ := List.mem_flatMap.mp hz
    split_ifs at hz
    · obtain rfl := List.mem_singleton.mp hz
      right
      refine ⟨g.visit.lo,?_,?_,hg _ hg' _ le_rfl (QULa.ival_hi_ge _)⟩
      · exact min_le_left _ _
      · change _ ≤ (g.visit.hull y.visit).hi
        rw [QULa.hull_hi]
        exact (QULa.ival_hi_ge _).trans (le_max_left _ _)
    · cases hz

theorem roster_volume (N : ℕ) (m : ℤ → Bool) (L k : ℕ) :
    HPL (fun z => 0 ≤ z ∧ z < L) (yRun N m 0 L k).diagonal ∧
    HPL (fun z => 0 ≤ z ∧ z < L) (yRun N m 0 L k).regular := by
  induction k with
  | zero =>
    refine ⟨(fun x hx => by cases hx),?_⟩
    intro x hx
    obtain ⟨i,rfl⟩ := rLeaves_visit x (List.mem_filter.mp hx).1
    exact rLeaf_HP ⟨by omega,by omega⟩
  | succ k ih =>
    have hc := hpl_filter (rSelect (k+1)) ih.2
    have hn := hpl_filter (fun x => !rSelect (k+1) x) ih.2
    have hd := hpl_append ih.1 (hpl_diag hc)
    have hg := hpl_off hc
    refine ⟨hd,hpl_append hn ?_⟩
    intro x hx
    obtain ⟨n,_,hx⟩ := List.mem_flatMap.mp hx
    exact hpl_correction hg hg (hpl_append hd hn) n x hx

theorem pending_volume (N : ℕ) (m : ℤ → Bool) (L k : ℕ) :
    ∀ p ∈ yPrun N m 0 L k, FHP (fun z => 0 ≤ z ∧ z < L) p.fam ∧
      ∀ i, HasGenerator m (p.fam.term i) := by
  induction k with
  | zero =>
    intro p hp
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    obtain ⟨i,rfl⟩ := rLeaves_visit x (List.mem_filter.mp hx).1
    constructor
    · rintro ⟨j,hj⟩
      have : j = 0 := by simpa [RFam.ofList] using hj
      subst j
      exact rLeaf_HP ⟨by omega,by omega⟩
    · rintro ⟨j,hj⟩
      have : j = 0 := by simpa [RFam.ofList] using hj
      subst j
      exact Or.inl rfl
  | succ k ih =>
    intro p hp
    let gs := yGens (k+1) (yRun N m 0 L k)
    have hg : HPL (fun y => m (0+y) = true) gs :=
      hpl_off (hpl_filter _ (QRCSD.Tgt.yRun_hard N m 0 k (L := L)).2.1)
    have hv : HPL (fun y => 0 ≤ y ∧ y < L) gs :=
      hpl_off (hpl_filter _ (roster_volume N m L k).2)
    rcases List.mem_append.mp hp with h | h
    · obtain ⟨p0,hp0,rfl⟩ := List.mem_map.mp h
      obtain ⟨h1,h2⟩ := ih p0 hp0
      refine ⟨fhp_rotate hv h1,?_⟩
      rintro ⟨i,n,j⟩
      have hgen := generator_layer hg (h2 i) n _ (List.get_mem _ j)
      exact hgen
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
      have h1 : HasGenerator m x :=
        Or.inr ⟨x.visit.lo,le_rfl,QULa.ival_hi_ge _,hg _ hx _ le_rfl (QULa.ival_hi_ge _)⟩
      refine ⟨fhp_integral hv (hv _ hx),?_⟩
      rintro ⟨n,j⟩
      have hgen := generator_layer hg h1 n _ (List.get_mem _ j)
      exact hgen


/-- A nontrivial initial pending visit has at most one soft letter.
If such a letter occurs, its full one-site buffer is the origin. -/
theorem pending_shape (N : ℕ) (m : ℤ → Bool) (k : ℕ)
    (p : ROrig L) (hp : p ∈ yPrun N m 0 L k) (i : p.fam.idx) (hd : 2 ≤ (p.fam.term i).deg) :
    let V := (p.fam.term i).visit
    0 ≤ V.lo ∧ V.hi < L ∧
      ((∀ y, V.lo ≤ y → y ≤ V.hi → m (0+y) = true) ∨
      ∃ c : Fin L, p.seed.visit = Ival.point c.val ∧ m c.val = false ∧
        2 ≤ V.len ∧ V.lo ≤ c.val ∧ (c.val:ℤ) ≤ V.hi ∧
        ∀ y, V.lo ≤ y → y ≤ V.hi → y ≠ c.val → m (0+y) = true) := by
  intro V
  obtain ⟨hv,hh⟩ := pending_volume N m L k p hp
  have hle := QULa.ival_hi_ge V
  refine ⟨(hv i _ le_rfl hle).1,(hv i _ hle le_rfl).2,?_⟩
  obtain ⟨hseed,hg⟩ := QRCSD.Tgt.yPrun_hard N m 0 k p hp
  by_cases hf : ∀ y, V.lo ≤ y → y ≤ V.hi → m (0+y) = true
  · exact Or.inl hf
  push Not at hf
  obtain ⟨y,hl,hr,hy⟩ := hf
  have hsoft := (hg i y hl hr).resolve_left hy
  rcases hseed with h | ⟨c,hc⟩
  · exact False.elim (hy (h _ hsoft.1 hsoft.2))
  rw [hc,QULa.point_lo,QULa.point_hi] at hsoft
  have he : y = c.val := le_antisymm hsoft.2 hsoft.1
  subst y
  rw [zero_add] at hy
  have hcf : m c.val = false := Bool.eq_false_iff.mpr hy
  refine Or.inr ⟨c,hc,hcf,?_,hl,hr,?_⟩
  · obtain ⟨z,hz,hz',hm⟩ := (hh i).resolve_left (by omega)
    have hne : z ≠ c.val := by
      intro he
      rw [zero_add,he,hcf] at hm
      cases hm
    change V.lo ≤ z at hz
    change z ≤ V.hi at hz'
    unfold Ival.len
    unfold Ival.hi at hr hz'
    omega
  · intro z hz hz' hne
    refine (hg i z hz hz').resolve_right ?_
    rw [hc,QULa.point_lo,QULa.point_hi]
    omega

theorem pending_short (P : PX.Params) (n : Birth.Stage.Numerics) (m : ℤ → Bool)
    (ω : Disorder) (q : PendIdxR (sOrigsYm P m 0 L)) :
    (pendRT _ q).visit.len ≤ (pendRT _ q).deg := by
  have hterm := QUSup.pend_metaYm P n m ω 0 L q
  have hs := sbs_prun P.χ n (SB.K P) m P.γ ω 0 (SB.K P) _
    (List.get_mem _ (origIdxYm P n m ω 0 L q.1))
  have h1 := hs.1.1
  have h2 := (hs.2 (((origOLYm P n m ω 0 L).get (origIdxYm P n m ω 0 L q.1)).e.symm q.2.1)).2
  rw [hterm.1,hterm.2]
  exact Nat.le_of_add_le_add_right (h2.trans ((Nat.add_le_add_right h1 _).trans_eq (Nat.add_comm _ _)))

end QATests
