import CommonBase.Games
import CommonBase.Heights
import CommonBase.Low
import CommonBase.Omega
import GamesTypes
import LitChecks.Contract
import Literature.CannotWin
import Literature.Coherence
import Literature.Contest
import Literature.CountableCut
import Literature.CutMove
import Literature.CutResult
import Literature.Determined
import Literature.Height
import Literature.HeightClosed
import Literature.HeightCodes
import Literature.HeightLimit
import Literature.HeightPlays
import Literature.HeightTape
import Literature.HeightTracks
import Literature.HeightTree
import Literature.History
import Literature.LowBase
import Literature.NoRank
import Literature.Plays
import Literature.RealConstant
import Literature.Simulation
import Traverse

set_option maxHeartbeats 0
set_option pp.maxSteps 200000
run_cmd masterAudit #[`CommonBase.Games,
  `CommonBase.Heights,
  `CommonBase.Low,
  `CommonBase.Omega,
  `Literature.CannotWin,
  `Literature.Coherence,
  `Literature.Contest,
  `Literature.CountableCut,
  `Literature.CutMove,
  `Literature.CutResult,
  `Literature.Determined,
  `Literature.Height,
  `Literature.HeightClosed,
  `Literature.HeightCodes,
  `Literature.HeightLimit,
  `Literature.HeightPlays,
  `Literature.HeightTape,
  `Literature.HeightTracks,
  `Literature.HeightTree,
  `Literature.History,
  `Literature.LowBase,
  `Literature.NoRank,
  `Literature.Plays,
  `Literature.RealConstant,
  `Literature.Simulation] #[`UniversalDet.Boundary.Goldberg420,
  `UniversalDet.Boundary.Sacks,
  `UniversalDet.Boundary.Solovay,
  `UniversalDet.Boundary.diagram_of_test,
  `UniversalDet.Expanded.paper,
  `UniversalDet.Forcing.DC,
  `UniversalDet.Foundations.Closed.games,
  `UniversalDet.Foundations.Concrete.tower_theorem,
  `UniversalDet.Literature.Cuts.countable,
  `UniversalDet.Literature.Cuts.games,
  `UniversalDet.Literature.Cuts.of_determined,
  `UniversalDet.Literature.Cuts.undetermined,
  `UniversalDet.Literature.Heights.complete,
  `UniversalDet.Literature.Heights.onto,
  `UniversalDet.Literature.Heights.presentation,
  `UniversalDet.Literature.Heights.projects,
  `UniversalDet.Literature.Heights.sound,
  `UniversalDet.Literature.Heights.tree_limit,
  `UniversalDet.Literature.Reduction.global,
  `UniversalDet.Stronger.Cone.proved,
  `UniversalDet.Stronger.martin_part,
  `UniversalDet.Weak.Universal,
  `VerificationMaster.CommonBase.below_two,
  `VerificationMaster.CommonBase.first_cut,
  `VerificationMaster.CommonBase.first_game,
  `VerificationMaster.CommonBase.low_segment,
  `VerificationMaster.CommonBase.omega,
  `VerificationMaster.CommonBase.presented,
  `VerificationMaster.CommonBase.reflected,
  `VerificationMaster.CommonBase.remaining,
  `VerificationMaster.CommonBase.supported,
  `VerificationMaster.CommonBase.via_games,
  `VerificationMaster.SelectionBase.base,
  `VerificationMaster.SelectionBase.below_omegaOne,
  `VerificationMaster.Support.small]
