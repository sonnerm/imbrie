import imbrie.CrowdedStageExact

noncomputable section
open MBL Matrix NormedSpace
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.RegularStage
open CrowdedRun RecordStage RecordStage.Words
open CrowdedRun.Stage (chosen carry principal off os ordinary fresh atoms atoms_sum split_sum)
open Birth.Records (Clock)
open GraphRotation.ConnectorGraded.Exact (defectSum exp_unitary)
open BoundedMBL.Interaction (ad ad_apply)
variable {d : Setup} {L : ℕ}

def shellWord (s : State d L) (β : ℝ) (k a : ℕ) (x : Word d.o L)
    (z : {z // z ∈ (principal s β k a x).roster}) : Word d.o L := by
  let p := principal s β k a x
  refine ⟨p.capped z.val.1 z.val.2.1 z.val.2.2,?_⟩
  intro w
  let v := p.triad z.val.1 z.val.2.1 z.val.2.2
  have hs : MFI.SupportedOn (v.supp.ival.chainSites d.o L) (v.expr w) := shell_support p w z.property (x.support w)
  unfold Principal.capped
  split
  · exact hs
  · exact fun i hi B => (hs i hi B).smul_right _

def gen (s : State d L) (β : ℝ) (k a : ℕ) (x : Word d.o L) :=
  (principal s β k a x).roster.attach.map (shellWord s β k a x)

def gs (s : State d L) (β : ℝ) (k a b : ℕ) := (chosen s a b).flatMap (gen s β k a)

theorem gen_eq (s : State d L) (β : ℝ) (k a : ℕ) (x : Word d.o L) (w : Disorder) :
    total w (gen s β k a x) = (principal s β k a x).A w := by
  let p := principal s β k a x
  simp only [gen,total,Principal.A,Principal.generators,List.map_map,Function.comp_def]
  exact congrArg List.sum (List.attach_map_val (l := p.roster)
    (f := fun z => (p.capped z.1 z.2.1 z.2.2).expr w))

theorem gen_crowded (s : State d L) (β : ℝ) (k a : ℕ) (x : Word d.o L)
    (hc : (principal s β k a x).crowded = true) : gen s β k a x = Stage.gen s β k a x := by
  apply List.map_congr_left
  intro z _
  apply (show ∀ {u v : Word d.o L}, u.data = v.data → u = v by rintro ⟨_,_⟩ ⟨_,_⟩ rfl; rfl)
  simp only [shellWord,Principal.capped,hc,↓reduceIte]

theorem gs_crowded (s : State d L) (β : ℝ) (k a b : ℕ) (hc : Stage.allCrowded s β k a b) :
    gs s β k a b = Stage.gs s β k a b := List.flatMap_congr fun x hx => gen_crowded _ _ _ _ _ (hc x hx)

theorem skew (s : State d L) (β : ℝ) (k a b : ℕ) (w : Disorder) :
    star (total w (gs s β k a b)) = -total w (gs s β k a b) := by
  have each (x : Word d.o L) (h : x ∈ gs s β k a b) : star (x.data.expr w) = -x.data.expr w := by
    obtain ⟨y,_,hy⟩ := List.mem_flatMap.mp h
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hy
    let p := principal s β k a y
    let v := p.triad z.val.1 z.val.2.1 z.val.2.2
    have hv : star (v.expr w) = -(v.expr w) := by
      change star ((2:ℂ)⁻¹ • (_-star _)) = -((2:ℂ)⁻¹ • (_-star _))
      simp [star_smul,star_sub,← smul_neg,neg_sub]
    change star ((p.capped z.val.1 z.val.2.1 z.val.2.2).expr w) = -((p.capped z.val.1 z.val.2.1 z.val.2.2).expr w)
    unfold Principal.capped
    split
    · exact hv
    · change star ((_ : ℂ) • v.expr w) = -((_ : ℂ) • v.expr w)
      simp [star_smul,hv]
  have sum (xs : List (Word d.o L)) (h : ∀ x ∈ xs, star (x.data.expr w) = -x.data.expr w) :
      star (total w xs) = -total w xs := by
    induction xs with
    | nil => simp [total]
    | cons x xs ih =>
      change star (x.data.expr w + total w xs) = -(_+_)
      rw [star_add,h x List.mem_cons_self,ih (fun y hy => h y (List.mem_cons_of_mem _ hy)),neg_add]
      rfl
  exact sum _ each

def rotation (s : State d L) (β : ℝ) (k a b : ℕ) (w : Disorder) : unitaryGroup (Config L) ℂ := ⟨exp (total w (gs s β k a b)),exp_unitary (skew ..)⟩

def weak (s : State d L) (β : ℝ) (k a b : ℕ) (u : Disorder) (N : ℕ) : State d L :=
  let G := gs s β k a b
  let t : Clock := ⟨k,.bch,0⟩
  let f := Series.correction G (os s β k a b) (ordinary s β k a b) t
  ⟨carry s a b ++ (List.range N).flatMap f,s.bank++atoms s β k a b,
    .add (.rotate G t s.tail) (.series f N),
    .advance s.pending (fun w => total w G) (fresh s β k a b u),
    fun w => rotation s β k a b w * s.U w⟩


theorem fresh_sum (s : State d L) (β : ℝ) (k a b : ℕ) (u w : Disorder) :
    let G := gs s β k a b
    ((fresh s β k a b u).map fun x => defectSum (total w G) (x.expr w)).sum =
      defectSum (total w G) (ad (total w G) (s.ref w) + total w (os s β k a b)) := by
  let A := total w (gs s β k a b)
  have h (xs : List (Word d.o L)) (serial : ℕ) :
      ((xs.zipIdx serial).map fun z => defectSum A (((principal s β k a z.1).origin u z.2).expr w)).sum =
      defectSum A (ad (total w (xs.flatMap (gen s β k a))) (s.ref w) + total w (xs.map (off s β k a))) := by
    induction xs generalizing serial with
    | nil => simp [total,ad_apply,GraphRotation.ConnectorGraded.Exact.defectSum_zero]
    | cons x xs ih =>
      simp only [List.zipIdx_cons,List.map_cons,List.sum_cons,List.flatMap_cons,Series.append]
      rw [ih _,← Prefix.integral_add,
        gen_eq _ _ _ _ _]
      congr 1
      let O := (principal s β k a x).O.expr w
      let B := (principal s β k a x).A w
      let Z := total w (xs.flatMap (gen s β k a))
      let Y := total w (xs.map (off s β k a))
      change (O+ad B ((principal s β k a x).reference w)) + (ad Z (s.ref w) + Y) =
        ad (B+Z) (s.ref w) + (O+Y)
      have ref : (principal s β k a x).reference w = s.ref w := by simp [principal,Principal.reference,State.ref,total,List.map_map,Function.comp_def]
      rw [ref]
      simp only [ad_apply,add_mul,mul_add]; abel
  simpa only [A,fresh,gs,os,List.map_map,Function.comp_def] using h (chosen s a b) 0

theorem weak_exact (s : State d L) (β : ℝ) (k a b N : ℕ) (u w : Disorder)
    (hs : s.Exact u w) : (weak s β k a b u N).Exact u w := by
  let G := gs s β k a b
  let P := os s β k a b
  let T := ordinary s β k a b
  let t : Birth.Records.Clock := ⟨k,.bch,0⟩
  let A := total w G
  let E := s.ref w
  let X := (s.U w : Op L)*boxHam d.γ w d.o L*star (s.U w : Op L)
  let f := Series.correction G P T t
  have init : X = E + total w P + total w T + s.tail.value u w + s.pending.value w := by
    change X = E + total w s.regular + _ + _ at hs
    rw [hs,split_sum s β k a b w]; dsimp only [P,T]; abel
  have conv := Series.converges w G P T t E
  have series := (conv.summable.sum_add_tsum_nat_add N).trans conv.tsum_eq
  have rot := BlockStage.transported_step A E (total w P) (total w T) _ _ X _ init series
  have unit : star (rotation s β k a b w : Op L) = exp (-A) := by
    change star (exp A) = _; rw [star_exp,skew]
  have lhs : (((rotation s β k a b w)*(s.U w) : unitaryGroup _ ℂ) : Op L) * boxHam d.γ w d.o L *
      star (((rotation s β k a b w)*(s.U w) : unitaryGroup _ ℂ) : Op L) = BlockStage.act A X := by
    change (_ * (s.U w : Op L)) * _ * star ((rotation s β k a b w : Op L) * (s.U w : Op L)) = _
    rw [star_mul,unit]; simp only [BlockStage.act,X,mul_assoc]; rfl
  change _ = (bareDiagonal w d.o L + total w (s.bank ++ atoms s β k a b)) +
    total w (carry s a b ++ (List.range N).flatMap f) +
    (BlockStage.act A (s.tail.value u w) + ∑' m, total w (f (m+N))) +
    (BlockStage.act A (s.pending.value w) + _)
  change (((rotation s β k a b w)*(s.U w) : unitaryGroup _ ℂ) : Op L)*boxHam d.γ w d.o L*star (((rotation s β k a b w)*(s.U w) : unitaryGroup _ ℂ) : Op L) = _
  rw [lhs,rot,Series.append,atoms_sum,Series.append,Tail.sum_layers,fresh_sum s β k a b u w]
  change _ = _ + _ + _ + (BlockStage.act A (s.pending.value w) + defectSum A (ad A E + total w P))
  simp only [T,ordinary,Series.append,E,State.ref,f,A,G,P,t]
  abel


theorem weak_crowded (s : State d L) (β : ℝ) (k a b N : ℕ) (u : Disorder)
    (hc : Stage.allCrowded s β k a b) : weak s β k a b u N = Stage.weak s β k a b u N := by
  have rot : rotation s β k a b = Stage.rotation s β k a b := by
    funext w; apply Subtype.ext
    change exp (total w _) = exp (total w _)
    rw [gs_crowded _ _ _ _ _ hc]
  simp only [weak,Stage.weak,gs_crowded _ _ _ _ _ hc,rot]

end ImbrieModel.RegularStage
