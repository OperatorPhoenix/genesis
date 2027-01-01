"""Conditional tests on linear responses, separate from native identification."""

from fractions import Fraction
from hashlib import sha256
from itertools import combinations, pairwise, product
from math import acos, comb, cos, expm1, log1p, pi, prod, sin

from .branch_scope import PINS as BRANCH_PINS
from .fabric_freeze import ROOT, pinned
from .ground_packet import GRADE
from .ground_packet import PINS as GROUND_PINS
from .joint_ledger import VELOCITY
from .stock_filter import require

PINS = {
    "chargelift": "ee2c395f244f7f37976239a07ff54ac27c28f0b935099d04cb100f38a8cf3865",
    "chargedeath": "59ba5e0a5eee4735697a458f3924cc3ccd8f40b1c2821f7dc21f664eaaa3fd88",
    "firstspread": "fd898b6c46dedcf3a74e1d37e361abb7e7f3c90c09fa3c6b2e93bcd3994df22a",
    "wallbudget": "6389563b5dc2cfb954d749822f564a239010c6fc934acbac387844863436732c",
    "wallpassage": "b15931d8f0ff1e6851e3ea055cd142ec0c5bf8b21623be5995fed9eb949c222e",
    "railscatter": "9101cd32d05e292c82d38c6b220ef2e5c7f7b8d8308defe30d5c6ce86cbc4d99",
    "railrigidity": "f71cd8dfc71e0a18cb3cd82a7f48b616a87b21ac3bd393b8eec1d0b24afbcd9e",
    "railflux": "c80c2cfa2db2efc9427074050a80ef0defdcb5a91edf66f39fdaa08ad430703d",
    "chargedturn": "f8668a60e1451332d83848ddb60fbca0467d8cf229c0dbeb506489c1601803ef",
    "railreturn": "2cc8e4300e7bd05bb80337743ba918fea0ee2cde4552112b8bb801e5f6cff2e4",
    "railturn": "df0adfa8f38cb5572a941f6f92e0b5ba9291232b42d4f2711ddbf320def11e7f",
    "latecharge": "73dbacb529c37e6ad7c9fdde1940e136419b48c24837e85b54b68fa7edb25df2",
    "flightprice": "216cd67de5a1819855cedfe16cabf30e0fc41061c55834849b10b727d20309ef",
    "bulkflight": "6f550c80c7c9f7740bdaa9c32ba91d34d7d2a4bcdac17ce910d92bd3dfdc30af",
    "localspectrum/cover": "b79435736143d71a29ad41fb535b2c2e071500ed68c931a33ef762939e0c9610",
    "localspectrum": "c13325ec2adb6293d481aa2483c65611f7edfdcb3cd22207bc711f11a9edf0ab",
    "continuumid": "fe652a6244355fb5cf8d8c7a6b45d88382ac56f845b99f9b3ca058bc08b4f2ce",
    "bathlimit": "5d7daa91c7ef18f5b1647e93183db8242e41ea57131c62d67e48dcd8b2a8e9c0",
    "bathclock": "cc2c1f70d87842ae13c1cc9ad66b34c94055672e036ba4816b27b2e55745e814",
    "recordfront": "200ac68eda0a87b374697fec0b950b912df1f4770da6405caf0e2e0e547af32a",
    "recordband": "a5d0eb4aa53bd2e69209be25bf310510bda29bbab3b8080dc3e25dd6db0fac7c",
    "fullcone": "f8a8bc435cffcd96ef7bd739a47469e57e5ce6cd92fab18887ca682341e5fdff",
    "localrecord": "f0bb957be4692aa37f097ae460d21640612d5cd756c068155e9e1023e20109e6",
    "carrierpatch": "13e234c8a12ac216cd65fb3a2836e6b2cfc7c97a4b682a2ea7734c0d39496703",
    "carrierrecord": "d3934d368b5628d618f3e71c78571af499651d5e6fa31372ff852dcfcba763df",
    "chargeframe": "3a47cbe69c79118ac4c315fabc28557bb710f90a327ae95d4d6cec81daea6953",
    "clockreturn": "d91daf7da5c95109fac136a15c6629a903005d2e4c7717ba127e59f559ff0072",
    "clockshift": "195bfa8883ec25f211f7bbd025d963f0bb3d1684ee8203124a77a2471b5033a6",
    "renewmemory": "f21549e327326515f9e3236445a04c7a5f903548cead3465cb4c502f07aeaf3d",
    "reassembly": "8cd8efeabbced5f6c306930b641e2f11adf7f2a509799b1e09897541b660afdb",
    "eventclock": "cd8ba4e6e5596966805a68db74e5ec9a79a7c4e0e468b8a3e13a491a5499d0fd",
    "clockrank": "6f4bc1f462cd8ac0d04ceafed9fee608a25f90ac9024a0294c01123d7351b0a0",
    "jointbeat": "b1d89011abbfe8eef25d3013c81e031e906225972a45334cfdbf56792eaf2fba",
    "beatrecord": "99da57562f67bd19ecef85504fa2249e4333aa68ba656d6d4f379401b623faa4",
    "beatbalance": "aa02a41790c5d9e2cbd76f9e8e22148c0b0bb45763e0227b4a5ffd326a3833b5",
    "clockfamily": "ef35ced827c83c04b6364d3f665294526fd945dcd0ef4bf1c30991c637abbe06",
    "clockbalance": "194b2da3eeff91e67a88ee098ccb817f34d1519169df1a470a562775f9d20062",
    "sourcebalance": "a98c830d78c44f1c316c8404db9229b4eb3247d1f2064055811da97a1901ff20",
    "crossfall": "0d14ae0d64daacee4b4ea23495c3b54feb1e45f0240aa516cb52597cdf28daea",
    "twovalley": "c262bfe153f8c6610726e1ffee0a4282c2c7b9cba88cbe7200b7d8f80d215586",
    "cornerbind": "02ce5e33b30910f0d99fa2565bb4a9587df2f20bae03e335cd1e3e4227d297e1",
    "cycleescape": "c04f5cb5cec0197c59319249ef0684ebdcb479e059c4f4f5a05398570687b2d5",
    "meanescape": "0de309ae82c5b5f334cd26aefbcac27735f60fda99abae1655128160946ed3b3",
    "chargefloor": "0ea03e8a2097d1101181982d60709c8078260a4e768cd6b7594dcefa38775bdf",
    "staticcell": "bfbaf7aec55a818c52c4689424750fb7fe9e92ddd1427f6aefcff2b57e8e0a95",
    "neutralcell": "6eb663654c33cf5e60102be3af9f3160c14d32fb7fba9bba1b70ad3db3663fb5",
    "massgroups": "06ff23a9f05e168efaebcdf43090afd138eff1949e088ef80343aacc25ef7afc",
    "manyorbit": "cc8709b45e84de384b941e96e95ed290adeea1bf35829c22c7cac3b306ea46d2",
    "orbitclock": "d128a24c909dc80d61b335ade288472304799e930fae70a9f160a9236dc138fe",
    "pairorbit": "e63c51992b2ba2c0b7fc786ca8e4cdc988b54fc62c53141eb890bea637c713b8",
    "mixedexit": "752b55fda7beebe5e624990b5ad0a5552ba34f1d659e91044c800d4f59c9634c",
    "wavebulk": "efc126b60163bbcbaf0f823ca4c0d11187655d76c80fcc6969d8c485826d9b7c",
    "gapclock": "7f680d4e185f116c36ce0cdfdbb5ef90ad091816885799b04d69a08245e0716b",
    "kickratio": "8a9cb7a1e962eae48d59313d01c4665ee02bda0a1b90824a5270e15ce2e6e411",
    "slowgravity": "d52d0081ebac939a322d5872df5c5518913932a4b65d47eb42039477098424be",
    "wavebind": "907bce95a12aa10bb36d206f8527747fa567a32b4b19c59bb1b95e30ffc9f269",
    "wavework": "93e53446a3d941f84dcce0e1a0f1847cec7bf7f052bad132630883a2b4d30c72",
    "heatwake": "12e52a21e54424cdaa39262e161fb29eb89170055b43b2d78d167dd180853716",
    "clockpath": "388bd192431010b7c1c710212e2e8c827a94230962d2fd0294342a8cf8b8d119",
    "sourceclock": "fbb422207c4d2c527750a42b69ee0c1c65a5c9b979a9c4ce6842f263acb244da",
    "pulsedelay": "6e83e1138134caa5d32c8e5b4ebece01c7f7fb065a376d8eac1a15c7b75f3b61",
    "restsignal": "b6ef6807e3e3ac60c759a0dd55c292e2e90672a7ad76cd6b3d24dc9b77f8d6c9",
    "lateband": "22d416b142b4367ed25446f208f7d35ba24516676b60c3d8a672528213500985",
    "layoutcost": "ec6e4a7e7ece4a99a50d738ba2cd1eafdd8cb979d551c8f56bbf1eba125732a6",
    "materialcone": "500be3df1fbe03cd96187e1722f4dfe3161014c51f307b320a742cc41b4a1e9f",
    "aperturebound": "6c073936eddfb97875fe1a8604a6c0f8323579a0d689ad8b75f67ee0986484ca",
    "roughzero": "85929dcc0e285fcf8ae655b3260312eea0546245682bb5e233d8c22a61abe4b6",
    "farcone": "cc0ee7e0eee42280d2138e25347b6b8bc8f99405bd70a7d3ab31eaa0a1ba061b",
    "slideprice": "5d6ff0ad90e7d2dd77a85abd73af4a93b6fca311bae8e0466f44eabb785433cf",
    "finitekick": "a37f15d262e9f37a5088a0fcea497dfd3847b3dc3624bc4c87dc3e5d439493f9",
    "compactkick": "984b207fb72603a9ec35d0ceef7b9d700e393241f5780721cfbff8746b2a8d1a",
    "quietkick": "933e557663875b7290a7f8a4c61e4501cd7086457cfe28294ba14500825ed039",
    "turnmoment": "9bac9519def697b422eb071fef381113a885f0877995d6bb785e089af5b54ceb",
    "turnweight": "ab3bc9e56eb1d7bfb28d37e2ff06108a2511b4b869d44c07441489fb9251a0f7",
    "bulkflux": "5015ab567cf9bab94ef2ebcc21360f8b491f2a185fe2b057f0d29f8dff43e59a",
    "bulkprice": "b942cb299c62fe7074c55c0ed0c4e8ae4c801bc4920396fb6dd0eff7cb4c69d2",
    "birthprice": "e2e094a0de5e98968f1f0592ec7b357907b0574ca27ac1d69ad921b88525c015",
    "coldprice": "660a1098f27e06c8843c0168f9e4836b024481b254b7abd9c9119db526f2260c",
    "idlepatch": "db61f3a604063c2aff02854887c531d6dc035a878779ccd60f783e9b5954fd46",
    "cubeprice": "cc5dbf377428e1c216fc4d18419a193448a886a2b6dcd47c740c4eeb8cb01520",
    "waveprice": "7829f2d68eacb929ff49c36fabbee3d33691a8b3c333d0bf956763b0f3747d66",
    "assemblyflow": "acfe0f99cfb82f9b836a4d8ef88568ace9efc42581057b6db65892f09152d0ca",
    "priceextent": "a5282a995d9fc13fb32fe5117c7b30203717b3f6f76222caebeda6d812beb9e8",
    "pricedflow": "18828702f95888b1822db23ce42ac08d53cd739a566c3d53c0cacb05c625da7a",
    "rawprice": "983ddf66ae114fa78bc5a89746e6f252115e79708370908eff72a926524b0886",
    "drivenprice": "e0fd8ed6a366541aeb23f69d1a3a68a37b08df94272aec08b7ad7b73986526cb",
    "recordcost": "48a66919da61e87dec83d339bcbef158a870ee461a86fd075f1c2d2a5ba5e903",
    "coldcontact": "5b4301d62044456639ec6f26600e9859196335e5c4c610f50492ce0fe3d08d04",
    "coldtriad": "22943dfc2c9faeaf0463b1545ff20683e8d101ab5cd52b29658e94da5ac866d8",
    "pulsewait": "6611ec4d38bb89bc34edf087fb4ce0e8240de39ba1fa0ccab11f0a9c897ab98a",
    "readytriad": "d1439a92646036a14ea949550d67028311ff5d9607e8550f8a2d1ce3fd055823",
    "passiveport": "b40790fb375f074e4879af07920c307c42ad971d1b2c967391cc8f8d9699e8c4",
    "loopratio": "627471ba2f1bd12b05ee0bdfb8f3ef087787cc0f609f034082997c9e29be4a10",
    "contactline": "8e5512d7510e1e711e1bc535432e959cdb64b7d53a6080265e217ae31282d22d",
    "readcapacity": "b58030c1d66b5df33ebb3d5479d1a1ae5c36992306b4a831cb86a41ed49f3479",
    "orderrecord": "05ba615b0fb608254846e2fa5b81660037a00a99143b2e4eb427ea8e81ae293f",
    "electricquotient": "84f0b91fb1ddd3006c80bb03e61d60d48cd0d4058659dc281a12926d6ed5ddf6",
    "meanread": "324faa39442ac76fe75169a5a330eedb8e574facb6a7dcaeb10f1837e0c9f258",
    "detector": "554c06a6addce69e2f559bacbb5974a3002a864beefb62b9dc1fcff4ff01f493",
    "magneticsector": "02550a35ae1b1afd53dc6799ba7de7001ce58321baccff9b25266d0eeb5005ad",
    "currentrange": "43b274fd1a42470e67d329056f3f35f3fa4e4e3508762bf6674211b164a258d5",
    "currentlocal": "610b064a1164a80b982682773ab9cc9b1df422c1837cc6a2fbb88664c158615a",
    "compactloop": "5d3b110ae2395c200fc3cf30d69f14098d5054103aefce1229489849d114d752",
    "compactnative": "b0a3eb95250138ca5eff4aa3159e53e7427347873177e837f16f56903aa1c6c1",
    "rawcurrent": "d9d64fc55e5f08fac335b867379c74d2591548d3482a3483106afdf7819e9b3b",
    "contestfield": "d8fda1d35165036ba79028d0ca0506df9d22ce912cfb778bf7e2425b38f23f6a",
    "fieldbirth": "ad530cf5693e2701a1b7c279059e0177e3810842f5505c37cd58ce0c3f721ecd",
    "turnbudget": "4525b7dc2d0bc4ed0fc8794716dfdbf88b4d9f1f61ed3ae34a4d8454175be6fc",
    "turnprice": "7742d7fa8b9dd1ea1a03f7bfa1386e50a7bb0e23d7340c23dd86d682676a94d0",
    "turnescape": "a3f2a75d7a5af7737e5f20ac359b9cd70cb899a0989b1e708feaed5b38ca7138",
    "loopfield": "99d3996d6bf2fd0702a3e8d71ce9843da4f86a83b317336f738c078322cb9d42",
    "triggerport": "5f18355f74b891f6d573c7e7af8c86b5585784942f32f390ae1ccbf515b93a5f",
    "entryangle": "bf61bfcc9da69dcbf5ba998a9df36a140a9347deed8f0e2df5fe931f9900a5c4",
    "cyclecapture": "abbdfbb80f944f07f8c534619425dc9c585aab21682bc53a95fd6c790cda969f",
    "pulseinverse": "7c39813bb782dace21e9cdb1fd11697d0813dc08ff7722fe8e3f28c017fcaf84",
    "freearrows": "de4273358b09cc53f68fca4d493d6d83295cf757b182dbf3de553146b4ffca6d",
    "signmedium": "6de8dd1efd13440454d9bd50c10f1a94b6e8a4971da26d89363a8947bef162f8",
    "reactor": "0df981d5a8d9d443a33c833a6fd65d36981ffce6bf93fdeccf322837d8221dbb",
    "portsettle": "0eca52b35b7d860a9ffa5ad771097a1e43209140e49d01b9c710578a7f039b8b",
    "reactioncone": "530f44637a31662ed15b9623e62f9076d7bab6720b2064a0b084079f6c3b8390",
    "readpole": "e2807292ef75b2bec62c1b3765fab780e5b1c1cced50ced5159833d59e640d06",
    "filterlaw": "311b0a32dd5e6d7293d226384bc45f1d4c16814dd66a12e01001a613af0a14cf",
    "driftpower": "2451b33ddaf981ab9a61fba8417ec7a65b0bfcb1099a4c8ace6586e382b07fdd",
    "lossmotion": "fc4388fb41b7e0e5bfa3982e2ae960c150f75d33eff367e630a957dfc6ebb312",
    "driftfield": "7a3a3d14cca254e22b8d44573ef8f525846be5638b777c475eab47a93b99c563",
    "mobileflux": "54df076d875fac259b0fb4a1042a9041d421f2127f0aeec54a30f72d6580eb23",
    "fluxstock": "ea4010a30a215ae582e6b2ce15d3c31c17d9f98a0275a782e66b713f205ec0e6",
    "fluxread": "6676691aa3fa0a2cf270f7feb42acd77caa5b7e0d6463b8b5c3b8584ca7bfb48",
    "memorysize": "4320329e786362ae7604d8062e4d41cfd7f2cd780d82eba78438575ef98a1bbc",
    "onevelocity": VELOCITY,
    "allways": "6fb5785ca31a32e1ceb5c8c5f1a47e879d253dd067f32f73b889dd191c44dda9",
    "samesignal": "2202995b1a1e4da3712aba8dfd3e8e78b7438ebe3a65da0efad87d0f8a5965d4",
    "fieldchoice2": "983c904cf82c433e13b8c87511dc4fc1fe195375f0454f96ca38f739951acfd6",
    "basincover": "09830becec968a8e82f50c33b74be01465018a4274f1acae77b83c6fda44006e",
    "poleflight": "98b1877900af2de3b8dfbff17cc883c944dd8812fb9a718de96866b5f439a7a0",
    "fluxpair": "3161ef2d3ff74c795717adcd4c2f1cef494b1aacbfa48907c296b3bd7bb27eb3",
    "tenreads": "ab2d66d0de40f43332881bd444d58bab3f920d4f5d9812b37fbde457a42397d9",
}
TAPS = "fixed periodic finite-cell finite-range linearization, identical displacements combined"
STABLE = "uniformly power-bounded real finite taps with regular local source and read in fixed units"
VECTOR = "effective three-dimensional polar response, common linear pencil, calibrated speed c>0"
MOMENT = "effective real symmetric pencil H, collocated orthonormal B, all-direction norm cap |k|"
AXES = "nine exact m(e_i,e_j)=1−δij after isolating effective center, m=‖H(k)Bx‖²"
LIMIT = "Conditional linear tests only. No microscopic current, energy calibration, autonomous source or physical field identification."


MEMORY = "real homogeneous linear center diagonalizable over the reals, fixed CB=I₃, full signed permutation covariance of impulse transfer"
RETAIN = "rank-one stationary impulse mean at every nonzero k"


PAIR = "prepared 78-coordinate positive uniform-mean graph with small square-summable signals"
LINE = PAIR + ", infinite lattice"


MOBILE = "infinite exterior-square Z with local flux D, uniformly bounded spatial square norm, fixed nonzero velocity v"
COMPACT = (
    "update discrepancy supported in radius R of (n+1)v, arbitrary internal timing"
)


DRIFT = "infinite attenuating pair exterior V=(I+Z)/2 with local flux D"
MARKER = "prepared 76-coordinate six-slot graph at positive uniform background on infinite lattice"


MATCH = "linear attenuated pair graph with one unit-edge marker velocity and fixed integer period P>4"


FILTER = "infinite pair graph, power-bounded finite real scalar Laurent filter of spatial shifts and Z preserving D pointwise"
ACOUSTIC = "fixed finite-norm unshifted disturbance with positive squared limsup away from zero velocity"
SHIFTED = "prescribed P=3 filtered linear exterior with exact edge correction, blank field and one marker"


READ = "uniform spatial square bound on finite vectors, 3D finite translation-invariant E=Cz and ρ=Dz, D=−ikᵀC+O(|k|²)"
TUBE = "scalar changes in a fixed tube about nv, v≠0"
FACTORS = "finite Q=B(X−1)^s times a finite product of X²−2fX+1, f=1−Σa_i(1−cos k_i), positive weights summing to at most one per factor, s≥0 integer, B(1,0)≠0"


PORTS = "infinite pair field, finite parallel +x ports, square-summable state, finite nonzero rotation parameters, passive coordinates omitted"
PLANES = "one or two adjacent planes normal to z"
FOREST = "periodic folded unitary field, selected edges on distinct sites forming a forest on the quotient, fixed nonzero rotation parameters"


WRAP = "parallel +x swaps, fixed rectangular periodic cell with m≥1 complete lines, passive flips omitted"
IID = "infinite parallel +x graph with independent active signs of common probability 0<p<1, uniform reference and section"


ARROWS = "linear cubic section with quarter-turn exchange, independent fixed arrows, one per active site, six equally likely signed axes, density 0<p≤1"
PULSE = "smooth compact divergence-free pure B launch, broad-packet limit before late macroscopic time in a region containing the stationary envelope"
SQUARE = "linear period-two cube with a single nonwinding xy square and unit current on each edge"


PULSE_LAYOUT = "quarter-turn arrow section with iid site choices and exponential component diameter tail or periodic layout with finite lifted components, common blank calibration"
TENSORS = "effective positive definite S and C in fixed frame, blank speed and amplitude calibrated"


CYCLES = "infinite 3D fixed-mean linear selector sector, finite static arrows at distinct sites, one quarter-turn swap per active site"
PLANAR_KICK = "single xy plane, signed x or y arrows, initially blank field and only active port inputs"


SELECTOR = "supplied five-tick 331-species section, common positive means and references, persistent sign bits, at most one active direction per site"


TRIGGER = "ten-tick threshold selector, supplied one-hot or inactive flags, synchronized blank intermediate banks, exact reference rails, joint signal norm ≤.01"
ENTRY = (
    TRIGGER
    + ", infinite lattice with just one directed xy square and inactive port amplitudes zero"
)
INCOMING = "absolutely continuous incoming history of quiet section V, norm N, r=1−b, b=1/(4T_square)"
ENTRY_LIMIT = "Prepared threshold sector. Finite native tests and infinite incoming results separate. No automatic wiring formation or moving body."


LOOP = "infinite cubic wedge field, finite divergence-free edge current, minimum fixed solution with zero free fixed projection"
TWO = "two disjoint translated xy unit squares along x at integer D≥2 or z at D≥1, either relative circulation"


TURN_BALL = ENTRY + ", joint physical signal norm ≤1/400 at launch"
TURN_BOX = (
    TRIGGER
    + ", periodic cube of side at least five, one directed xy square and unused ports zero"
)


PRICE = TURN_BALL + ", physical norm at most .001295"


COMPETITION = "878-coordinate ten-tick selector, seven groups of eight square inputs per site with independent gain and no field feedback"
CONTEST_BOX = COMPETITION + ", periodic side five, native binary64"


BIRTH = (
    COMPETITION
    + ", infinite lattice, independent uniform startup boxes including paired y controls held fixed, independent uniform signed contrasts on every wave pair in all ten stages scaled by ε exp(−|x|₁)"
)


RAW_LOOP = (
    COMPETITION
    + ", prescribed resolved xy square with idle elsewhere on infinite lattice, ten lifted histories with physical norms ≤.0025 each"
)


RESOLVED = (
    COMPETITION + ", resolved infinite medium, exact means and quiet unitary section"
)


DETECTOR = (
    TURN_BALL
    + ", resolved 878 graph, compact J=.001 square, mirrored label 25 arms at heights ±4 filtered by Z²−I, total writer norm .00009 to .00011"
)
ARMS_PIN = "5459aca0697c9a7e635e113c2f12c683d43b09101ab59eed2ece7bf605e5d158"


ORDER_PAIR = (
    COMPETITION
    + ", resolved infinite positive xy squares at heights 0 and 2, one calibrated residue, compact B current −4δ in threshold units, C empty, sufficiently small fixed δ then well separated compact incoming foci"
)


LINE = "infinite reciprocal path with positive unit taps, divisive constant 16/11 and shrink 2^-20, one additional center contact"


RATIO = "calibrated elementary xy square pair, quiet tails, no prior overlap from packets, separate nonzero deposits, same-residue settled changes"


PASSIVE = (
    COMPETITION
    + ", resolved finite planar or specified two-plane array, subthreshold growing cones, independent centered equal-variance fields with bounded fourth moments, fixed signed gains"
)
FORECAST = (
    COMPETITION
    + ", calibrated parallel xy pair at z separation two, only bank-zero B storage 0 and 2 initially populated"
)


TRIAD = "three positive unit self terms and reciprocal negative unary edges, c=16/11, τ=2^−20, independent initial errors ≤τ/8 around (sA,sA,0), s=±1 and A in [.2,.6]"


COLD = "resolved 881 graph, origin +x, empty triangles, one field residue, ε in [.008,.009] and calibrated controls"


DRAW = "881-species cold receiver, exact noncompetitor references, all 56 competitor entries per site independent uniform [.1,1], two-site direction differences ε in [.008,.009] in bank two, local launch norm error ≤1e−7"


RANK_CONSEQUENCES = {
    "clockmargin",
    "clockscatter",
    "clockcompare",
    "windowrate",
    "windowphase",
}


def cases():
    yield (
        "chargelift",
        "liftflight",
        "uniform charged interior and contact transient",
        "bounded scaled entry derivatives on compact regular pieces at fixed indices",
        "field derivative including elapsed slow time",
        "the free field derivative follows the slow flow to order lambda with fast variation weighted by lambda",
        "require the same vanishing derivative error for uncorrected speed",
    )
    yield (
        "chargelift",
        "chargedchain",
        "one uniform carrier pair of fixed nonzero polarization and zero scalar launch",
        "amplitude epsilon times a draw with fixed density on [1,2], ideal means and fixed finite number of encounters",
        "fraction of the extrapolated crossing measured from the preceding input",
        "fractions converge jointly to independent uniforms with slow speeds given by the charged return law",
        "infer exact independence at fixed nonzero amplitude",
    )
    yield (
        "chargelift",
        "liftcost",
        "limiting charged return process",
        "positive incident upper speed and fresh independent uniform limiting fractions",
        "upper arrival speed and cumulative slow flight duration",
        "upper speeds diverge almost surely and the sum of slow durations has finite expectation",
        "deduce an actual fixed speed threshold crossing from the limiting process alone",
    )
    yield (
        "chargelift",
        "liftcheck",
        "reduced uniform ensemble with two measured contact fractions",
        "128 dyadic amplitude draws with extended precision interior and short paired reversals",
        "first route and upper return speed",
        "62 reach the opposite wall first and maximum return error is below 2.06e-6",
        "deduce independent fractions from finite correlations",
    )

    yield (
        "chargedeath",
        "chargepair",
        "uniform weak reciprocal sector with equal carrier component means",
        "small section states on both sides of a step, including admissible blank lower rails",
        "actual second correction after the first correction",
        "T is at least .49 N minus .2 times the summed input mean excess magnitude",
        "use the unclipped first pair as the actual second input",
    )
    yield (
        "chargedeath",
        "chargedamp",
        "one uniform timing class with fixed auxiliary preparation",
        "weak states with potentially nonideal common pair means",
        "circulation sign and exponentially weighted absolute circulation",
        "the exact positive multiplier preserves sign and the weighted reading decreases at the stated rate",
        "assume unweighted absolute circulation decreases at each step",
    )
    yield (
        "chargedeath",
        "chargefade",
        "uniform weak histories with equal component means",
        "remain in the small tube through twice a positive integer k sections",
        "absolute circulation at section 2k",
        "the bound 4000/k excludes nonzero circulation on complete bilateral weak histories",
        "infer the carrier vanishes or apply the bound to spatial renewal",
    )

    yield (
        "firstspread",
        "frontcarrier",
        "growing periodic cubes under weak bulkflight scaling",
        "independent standardized slots with finite fourth moment, m = o(log(1/(r sqrt(V))))",
        "scaled carrier RMS through m sections after first failure",
        "with high probability the frozen signed-wall rotation has error bounded by C^(m+1) r sqrt(V)",
        "continue the ideal scalar recurrence across the failure",
    )
    yield (
        "firstspread",
        "frontlocal",
        "same short continuation with Gaussian launches and log inverse scale of order at most volume",
        "common adaptive offset, fixed nonempty windows, sublinear level count times both tolerance and carrier error tending to zero",
        "histogram of local circulation sums divided by squared scale",
        "limiting histograms have no atoms and fitted intervals cannot retain a positive fraction",
        "choose a separate observation age at every site",
    )
    yield (
        "firstspread",
        "fronttotal",
        "independent standardized slots with finite fourth moment",
        "scale times volume tends to zero and offset is little-o of log of its reciprocal",
        "total circulation divided by (r² sqrt(V))",
        "the weak limit is centered normal with variance two even for independent symmetric two-point launches",
        "apply this total fluctuation bound with scale equal to reciprocal volume",
    )
    yield (
        "firstspread",
        "frontsample",
        "finite frozen carrier comparisons",
        "sixteen uniform histories plus one reduced Gaussian approach on a five-cube followed by fifty native ticks",
        "carrier discrepancy and total circulation change",
        "the spatial RMS stayed below 6.79e-6 and absolute change in scaled sum below 1.13e-7",
        "infer a population distribution from the one spatial sample",
    )

    yield (
        "wallbudget",
        "wallcost",
        "one occupied class on a periodic reciprocal cell",
        "zero initial excess, bounded weak carriers, scalar gradients, increments and overshoot at every section",
        "pair mean excess and two threshold corrections",
        "excess stays below four times the weak scale and each correction has scalar acceleration coefficient at least two",
        "apply the same bounds after a rail passes through the shrink interval",
    )
    yield (
        "wallbudget",
        "wallbudget",
        "weak path with any number of contacts",
        "sum absolute excess over four entries and average over sites, retaining the actual lag copy",
        "cumulative threshold and mean corrections",
        "the budget is bounded by forty times the endpoint allowance plus forty times the summed kinetic and carrier allowance",
        "drop the lag copy error when testing scalar work",
    )
    yield (
        "wallbudget",
        "wallcurrent",
        "weak trajectories on possibly growing periodic cells",
        "full-cell spatial average, carrier bound r at most the weak scale s",
        "time variation of mean circulation divided by r squared",
        "variation is bounded by a cell-independent constant times s plus elapsed sections times s squared",
        "cancel current across the boundary of an arbitrary subregion",
    )
    yield (
        "wallbudget",
        "wallselection",
        "adaptive observations on the weak paths",
        "diffuse initial scaled mean limit, probability floor on selection and uniformly vanishing drift bound",
        "limiting selected scaled mean circulation",
        "the limiting law stays diffuse and initial absolute continuity is preserved when supplied",
        "infer diffuse mean circulation from independent centered sites on growing cells",
    )

    yield (
        "wallpassage",
        "wallgraph",
        "fixed periodic cell, one occupied timing class",
        "ideal starting means and trajectories confined to a common weak tube",
        "contrast projection at fixed total elapsed time",
        "the projection is injective across switch histories and the mean graph has Lipschitz constant at most one quarter",
        "infer a duration-independent inverse bound",
    )
    yield (
        "wallpassage",
        "wallvolume",
        "fixed-cell weak tube with bounded switching count",
        "launch volume includes the unscaled scalar mean and observation age is at most T divided by r",
        "volume reaching a given scaled wall chart set",
        "the cost grows exponentially in the switch count with a linear horizon factor",
        "condition on an exact launch mean and retain the same volume estimate",
    )
    yield (
        "wallpassage",
        "wallrepeat",
        "side-three cell with prescribed means and auxiliary banks",
        "tight uniformly absolutely continuous launch family in full scaled coordinates including unscaled mean",
        "completion of any fixed positive number of rearmed encounters",
        "the completion probability tends to one as strength tends to zero",
        "infer indefinite survival at fixed amplitude",
    )
    yield (
        "wallpassage",
        "wallcontinuum",
        "same side-three ensemble and fixed encounter count",
        "selection retains probability uniformly bounded away from zero",
        "scaled incident and scattered speeds and, with full carrier coordinates, scaled circulation",
        "every subsequential limiting law of each reading is absolutely continuous",
        "apply the circulation conclusion to zero carriers",
    )
    yield (
        "wallpassage",
        "walltraverse",
        "reduced spatial contacts with spectral interior propagation",
        "zero-carrier side-three launches 7 and 11, strength one in one hundred million",
        "first switches and site masks over four contacts per launch",
        "both settling cutoffs agree through three long traversals in each trial",
        "claim a continuous native charged simulation",
    )

    yield (
        "railscatter",
        "wallbound",
        "side-three periodic contact tangent",
        "forward free comparison from zero excess or reverse comparison with finite future first moment and causal memory",
        "sum of weighted positive impulses",
        "the feedback coefficient is at most .82 in either comparison",
        "propagate the decaying memory backwards by its inverse",
    )
    yield (
        "railscatter",
        "wallclear",
        "side-three periodic contact tangent",
        "incoming free scalar wave of strictly positive mean speed and zero past excess",
        "last strictly positive impulse and corrected outgoing speed",
        "all impulses cease after finite time with strictly negative outgoing speed",
        "exclude future contacts after an opposite-wall flight",
    )
    yield (
        "railscatter",
        "wallinverse",
        "contact tangent on any fixed finite periodic cell",
        "assigned start and end sections with zero initial mean excesses",
        "map from input wave to full corrected output wave",
        "the finite-step map is a piecewise linear homeomorphism with Lipschitz inverse",
        "infer duration-independent inverse constants",
    )
    yield (
        "railscatter",
        "wallonto",
        "side-three periodic scattering",
        "incoming and outgoing full free waves extrapolated to common time zero",
        "scattering between open mean-speed half-spaces",
        "the map is onto and locally piecewise linear with locally Lipschitz inverse",
        "recover the incoming field from mean speed alone",
    )
    yield (
        "railscatter",
        "wallpass",
        "one weak side-three contact with asynchronous switches",
        "compact transverse arrival ensembles with bounded scaled fluctuations and prescribed rails",
        "limiting outgoing velocity and leading carrier actions",
        "push forward the arrival law through scattering with unchanged leading actions up to a separated turn or transverse new boundary",
        "require exact finite-step switch masks to coincide at ties",
    )
    yield (
        "railscatter",
        "wallcheck",
        "finite side-three and side-four controls",
        "434 tangent launches and fourteen selected short native comparisons per side",
        "corrected speed and sitewise switch decisions",
        "all sampled speeds turn negative and both scales have seam mask misses on each side",
        "claim universal side-four clearance from the sample",
    )

    yield (
        "railrigidity",
        "railshear",
        "linear branches at the positive fixed wall of the reciprocal section",
        "arbitrary occupied bank perturbations on a fixed periodic cell with reference and unused banks prescribed",
        "joint polynomial invariants of free and single-site switched derivatives",
        "only carrier contrasts and their lags can enter such a polynomial",
        "use the interior derivative alone to eliminate all background variables",
    )
    yield (
        "railrigidity",
        "railrigidity",
        "full twelve-entry occupied bank per site across the switches",
        "first integral on a neighborhood of the positive fixed wall with Taylor remainder little-o of order k",
        "Taylor terms of degrees one through k minus one",
        "these terms vanish and analytic integrals are locally constant",
        "flatness alone forces every smooth integral to be locally constant",
    )
    yield (
        "railrigidity",
        "railgaptest",
        "rational switched tangent checks",
        "strict arrival fractions one eighth and one half plus a finite spectral grid",
        "difference of determinant loss divided by one plus speed gain",
        "the difference is strictly between 7.5 and 7.6 times ten to the minus seven",
        "infer the all-cell result from the finite grid alone",
    )

    yield (
        "railflux",
        "railflux",
        "fixed periodic cell, auxiliary paired section",
        "continuous compact density in mean, velocity, actions, scalar fluctuation energy and circulation inside a transverse first-hit tube",
        "arrival velocity, fast coordinates and fractional overshoot",
        "the arrival strip has limiting velocity-weighted inverse-flow density in total variation with an independent uniform fraction",
        "include discrete hit time in total variation against continuous time",
    )
    yield (
        "railflux",
        "railspread",
        "one occupied timing class and prescribed means",
        "incoming density on a sufficiently small fixed neighborhood of the reference slow preparation with small nonconstant scalar energy",
        "first inward leg after a common-branch contact",
        "limiting lower probabilities of opposite arrival, turn before zero and turn after zero are .05, .05 and .03",
        "average the uniform gain across arbitrary asynchronous clips",
    )
    yield (
        "railflux",
        "railtransfer",
        "same transverse common branches on a fixed cell",
        "small scalar spread and scaled circulation bounded away from zero",
        "scaled energy change and relative determinant loss per incoming speed",
        "the uniform laws acquire errors of order scalar fluctuation energy and its square root respectively plus vanishing remainders",
        "infer a relative determinant loss bound at zero total circulation",
    )
    yield (
        "railflux",
        "railspatial",
        "periodic four-cube with reduced approach and 85 native ticks",
        "four shared-noise contacts and four intermediate phase controls",
        "first contact fraction and reflected mean speed",
        "at 200000 the observed fractions reverse the nominal gain ordering and matched intermediate gains differ by less than two parts in ten million",
        "infer outgoing flight probabilities from eight contacts",
    )

    yield (
        "chargedturn",
        "chargedphase",
        "uniform five-tick interior before first positive rail",
        "ideal means, F and G zero and a fixed nonzero scaled carrier pair",
        "interpolated first geometric hit index",
        "the slow arrival index has a direction-dependent correction of minus one half for unit current with imaginary unit lag",
        "apply the half-section offset to arbitrary carrier directions",
    )
    yield (
        "chargedturn",
        "chargedturn",
        "first weak reversal with homogeneous carrier",
        "unit current and imaginary unit lag scaled by epsilon times a draw with fixed density on [1,2]",
        "return before zero, return after zero or opposite boundary",
        "the limiting uniform contact phase selects three regimes with opposite-boundary probability about .516",
        "each fixed preparation must reach the opposite boundary",
    )
    yield (
        "chargedturn",
        "chargeloss",
        "uniform reversal in the original contrast variables",
        "fixed scaled direction with nonzero circulation at weak first contact",
        "fractional circulation loss divided by incident speed through the logarithmic layer",
        "the loss coefficient lies between .034 and .077 even when leading contrast energy loss vanishes",
        "unchanged contrast energy implies unchanged circulation",
    )
    yield (
        "chargedturn",
        "chargedcheck",
        "finite reduced homogeneous calculations",
        "two selected contact fractions at three arrival times and a separate unfitted sweep",
        "turn outcomes and first geometric crossing indices",
        "both turn at twenty thousand while outcomes split at two million and sampled crossing indices agree with the corrected prediction",
        "use these reduced trials to establish a native long-time probability",
    )

    yield (
        "railreturn",
        "railreturn",
        "uniform carrier-free raw returns",
        "one uniform initial phase with fixed speed below a sufficiently small fixed threshold and ideal means",
        "first outgoing threshold crossing counted in sections",
        "almost sure exit with finite expectation despite exceptional nonexiting starts",
        "all fixed initial phases must exit",
    )
    yield (
        "railreturn",
        "railtail",
        "same deterministic return map",
        "initial phase uniform and weak speed fixed below a sufficiently small threshold",
        "tail probability of exit time",
        "two-sided power order with exponent between 1.99871368486 and 1.99871368487, hence infinite second moment",
        "exact asymptotic prefactor",
    )
    yield (
        "railreturn",
        "railscale",
        "uniform incoming phase on the blank scalar preparation",
        "fixed weak threshold and initial speed tending to zero",
        "fixed-length phase lists and scaled stopping time",
        "independent uniform phase limit and scaled mean approaching 0.95715935",
        "independently sampled phases at finite speed",
    )
    yield (
        "railreturn",
        "railskip",
        "interval checks against approximate skipped flights",
        "twelve prescribed scalar launches, twelve arrivals each",
        "phase and outgoing velocity",
        "144 finite contacts enclosed at the proposed indices",
        "these finite contacts determine the stopping time distribution",
    )

    yield (
        "railturn",
        "railturn",
        "uniform reciprocal scalar with blank carrier and ideal means",
        "fixed shrink, incident speed tending to zero and overshoot fraction in the unit interval",
        "inward speed after mean relaxation relative to incoming speed",
        "continuous three-piece limiting gain with both amplification and attenuation",
        "arbitrary spatially varying arrivals",
    )
    yield (
        "railturn",
        "railenergy",
        "uniform blank carrier from zero scalar and negative lag",
        "integer approach m with incoming speed A/(m-xi) tending to zero",
        "post-contact contrast energy relative to incident energy",
        "limit is the squared phase-dependent gain, excluding conservation of this contrast energy",
        "all possible raw-state invariants excluded",
    )
    yield (
        "railturn",
        "railcheck",
        "finite native uniform rail comparisons",
        "64 starts near arrival and 12 approaches from zero",
        "raw rails, means and speed ratios",
        "small speeds agree within 0.00005 and larger speeds can give raw negative rails",
        "outer speeds governed exactly by the tangent rule",
    )

    yield (
        "latecharge",
        "flightwindow",
        "simultaneous Gaussian growing-cell limit",
        "e_L=L^-1+r L^(7/3) log^(4/3)(2L) tends to zero and slow horizon diverges at most as log(1/e_L)/128",
        "survival cost and conditioned launch statistics",
        "same limiting rate and finite-site launch law with conditional mean path on fixed slow intervals",
        "uniform survival on the infinite horizon",
    )
    yield (
        "latecharge",
        "latebudget",
        "guarded reversible reciprocal section",
        "launch divergence at most nC against scaled standard normals and a common selected age from m prescribed times with passage guaranteed",
        "output carrier relative entropy",
        "per-site cost bounded by C plus log(m)/n, energy and normalization terms independent of elapsed time",
        "a private adaptive age per site",
    )
    yield (
        "latecharge",
        "latecharge",
        "local signed circulation in launch amplitude squared units",
        "bounded launch information per site, guarded to a common age, log menu size and log inverse amplitude O(n), fixed windows",
        "best fraction fitted by K unbounded-location levels of radius epsilon",
        "fraction vanishes in probability if K=o(n) and K epsilon tends to zero, including retrospective levels",
        "fixed total singular data without a fresh entropy comparison",
    )

    yield (
        "flightprice",
        "flightprice",
        "weak iid Gaussian reciprocal launches",
        "global guard through fixed slow horizon, growing cells first then long slow horizon",
        "negative log survival probability per site",
        "iterated lower and upper limits agree between 0.020490760 and 0.020490762",
        "infinite survival at fixed cell size",
    )
    yield (
        "flightprice",
        "flightlaw",
        "conditioned weak Gaussian starts",
        "translation invariant global guard and prescribed bounded number of launch sites in the iterated limit",
        "comparison to correlated carrier lag pairs and shifted scalar slots",
        "vanishing relative entropy per site and total variation convergence on fixed numbers of sites even with growing separation",
        "total variation convergence on the full growing lattice",
    )
    yield (
        "flightprice",
        "flightcharge",
        "circulation at conditioned launch",
        "same ordered limits for weak Gaussian preparation, charge scaled by amplitude squared",
        "one site and spatial mean",
        "centered Laplace marginal of scale sqrt(Vminus Vplus) and spatial mean tending to zero in conditional probability",
        "late microscopic distribution after inverse amplitude times",
    )
    yield (
        "flightprice",
        "flightfit",
        "interval Taylor and reduced Gaussian controls",
        "degree 228 and four matched preparations per size and seed",
        "continuum cost bracket and 32 first failures",
        "positive root bracket and mixed finite delays including earlier exit at side eight",
        "selection rate inferred from finite delays",
    )

    yield (
        "bulkflight",
        "flightpeaks",
        "periodic reciprocal field through the first failing section",
        "bounded scaled energy and mean velocity, initial mean interior, r L^(7/3) log^(4/3)(2L) tending to zero",
        "scaled carrier and centered scalar peaks including lags",
        "r times the peak square sum on bounded slow intervals is O(L² log²(2L))",
        "pointwise bound independent of cell size",
    )
    yield (
        "bulkflight",
        "flightaction",
        "one occupied paired residue in the growing-cell regime",
        "bounded launch budget with the peak estimate and smooth spectral weights",
        "weighted actions, mean and velocity through first failure",
        "weighted action changes vanish and the launch spectrum determines the slow mean force",
        "uniform assertion for arbitrary individual mode indicators",
    )
    yield (
        "bulkflight",
        "flightexit",
        "growing cubes under the weak scaling and exact references",
        "six iid centered unit variance slots with finite fourth moment, no mean subtraction",
        "first invalid native tick multiplied by r/5",
        "convergence in probability to the positive transverse hit near 0.418180",
        "post-failure evolution by the same section equations",
    )
    yield (
        "bulkflight",
        "flighttest",
        "reduced reciprocal controls and quadrature",
        "three uniform seeds on five cube sizes plus matched sign reversals",
        "first invalid stage and sign",
        "stage three numerator first in all thirty runs including two negative side-four seed pairs",
        "independent native trials for every mirrored history",
    )

    yield (
        "localspectrum/cover",
        "specmesh",
        "retrospective fit of K real levels to a fixed local circulation",
        "guarded entropy comparison with square carrier and lag boxes of half-width s and p=8Kr/s² below one",
        "expected fraction of all readings within radius r, zero on guard failure",
        "grid and entropy bound tends to zero for K=o(n) and p tending to zero at bounded information per site",
        "one fitted level per site at a single age",
    )

    yield (
        "localspectrum",
        "specfloor",
        "growing bounded product boxes and guarded volume preserving injections",
        "entropy at most nC against product volume and fixed translated menus with B conflict colors",
        "joint limits of guard and empirical law over prescribed ages",
        "expected guard-weighted divergence to the limiting reference law is at most BC",
        "state dependent time selection without paying for the selected fraction",
    )
    yield (
        "localspectrum",
        "specshell",
        "five-tick reciprocal regular energy and charge surface",
        "normalized coarea mass before conditioning at least exp(-nC0) and prior entropy per site at most C against the conditioned law",
        "limiting empirical local response law on success",
        "comparison to ambient product marks costs at most B(C+C0) in guard-weighted expected divergence",
        "arbitrary singular preparation at the same totals",
    )
    yield (
        "localspectrum",
        "specprice",
        "retrospective selection from guarded empirical marks",
        "positive limiting selected fraction and atomless limiting reference under the entropy bound",
        "realized selected limiting distribution including local circulation",
        "no atom even at a data-dependent level, with selection entropy penalty at most the binary entropy after weighting by the fraction",
        "vanishing fraction or shrinking grid with only finite-size diffuseness",
    )
    yield (
        "localspectrum",
        "speccheck",
        "finite product and shell algebra tests",
        "five even binary rings and planted uniform carrier coordinates",
        "overlap, histogram splits and two-coordinate determinant",
        "color correction restores the exponential bound and separated charge signs share energy",
        "empirical spectrum of actual surviving bodies",
    )

    yield (
        "continuumid",
        "idtransfer",
        "period four free parity carrier",
        "small two-lag quadratures on complementary parities with zero scalar",
        "distance to a two-site translation and return",
        "arbitrarily close transfers and returns of both slots with conserved variable charge",
        "generic nonlinear carrier without parity",
    )
    yield (
        "continuumid",
        "iderase",
        "diagnostic overwrites of the near-transfer state",
        "prescribed interventions with summable losses and variable transfer gaps",
        "remaining signed charge",
        "common positive factors preserve distinct input values",
        "autonomous repair without interventions",
    )
    yield (
        "continuumid",
        "idrenew",
        "period eight conjugate symmetry cell",
        "small invariant chart with its own finite measure and fixed positive tolerance",
        "repeated nonlinear near transfer",
        "positive relative volume with variable charge at each tolerance",
        "almost sure recurrence of a specific null seed from volume preservation alone",
    )
    yield (
        "continuumid",
        "idcontact",
        "late contact on a repeated y-sign pattern",
        "new lifted launch with scalar current and lag contrasts and an untouched reference plane",
        "two successive differences from three planes",
        "original circulation recovered from the two carrier arrays",
        "continuous nondisturbing measurement of arbitrary layouts",
    )
    yield (
        "continuumid",
        "idscale",
        "conditional additive circulation assignment",
        "nontrivial subgroup with zero isolated",
        "allowed spacings",
        "a positive generator is required by separation",
        "quantization inferred from conservation alone",
    )
    yield (
        "continuumid",
        "idcheck",
        "finite carrier controls",
        "separate reduced recurrence, native stored snapshots and lifted contact starts",
        "modal enclosures and recovered charge",
        "five transfer brackets and fifty finite contact checks",
        "uninterrupted native simulation to the largest modal time",
    )

    yield (
        "bathlimit",
        "bathdrift",
        "weak reciprocal field on a growing cone",
        "six independent centered unit variance slots with all moments at scale N^-2 and common scalar background a with |2a| below 6/55",
        "matched free comparison at time TN",
        "normalized scalar adds T squared times the average of 2C/(1-C squared) for C=B+2a and carrier discrepancy vanishes locally",
        "fixed positive amplitude",
    )
    yield (
        "bathlimit",
        "bathlaw",
        "late fixed aperture observations",
        "weak cone with smooth square-root subdensity and separated late visits before wrap",
        "joint normalized law at prespecified centers",
        "total variation convergence to independent shifted free Gaussian snapshots",
        "lattice-valued noise without smoothing",
    )
    yield (
        "bathlimit",
        "bathbit",
        "measurable binary comparisons",
        "separated snapshots under the joint total variation limit",
        "possibly size-dependent bits",
        "any later bit guess succeeds at most at the majority baseline plus vanishing error",
        "common extra random bit",
    )
    yield (
        "bathlimit",
        "bathcheck",
        "reduced Gaussian comparison",
        "two matched seeds at four sizes and two observation times",
        "sixteen spatial comparisons",
        "finite free forcing and paired differences checked at zero background",
        "native measurement of total variation",
    )
    yield (
        "bathclock",
        "bathmix",
        "weak local input to a counter",
        "age-independent finite table at each scale on a fixed aperture and prescribed integer drift at frozen positive macroscopic time",
        "limiting occupation tape",
        "mixing before finite memory updates",
        "persistent external phase",
    )
    yield (
        "bathclock",
        "bathrate",
        "integer counts on a mixing input",
        "q finite states with bounded increments and fixed error on a positive prefix fraction with nonvanishing probability",
        "reliable slope",
        "rational with reduced denominator at most q",
        "average frequency alone",
    )
    yield (
        "bathclock",
        "bathpair",
        "retrospective ratio of two bounded counts",
        "product mixing tapes at frozen time with nonvanishing success probability on a positive fraction of live prefixes at fixed tolerance",
        "retrospective fit in a compact positive ratio range with arbitrary intercept",
        "success away from ratios of individually tight positive rational rates with respective denominator bounds has vanishing probability",
        "shared random tape",
    )
    yield (
        "bathclock",
        "bathsign",
        "zero background weak scalar sign",
        "normalized observation at unit macroscopic time",
        "positive fraction vs initial symmetry",
        "positive probability between .58 and .60 and interval averages follow the bias, yet independent sign counts lose every fixed-tolerance prefix fraction even with fitted intercept and compact positive slope range",
        "a time independent fair sign law",
    )
    yield (
        "bathclock",
        "bathcounts",
        "synthetic prefix sweep",
        "two seeded trials with five fixed counter pairs and tolerance one",
        "best hit counts and endpoint fits",
        "independent random counts lose matches while shared tapes permit perfect agreement",
        "inference of an asymptotic mixing theorem from two trials",
    )

    yield (
        "recordband",
        "bandrecord",
        "translation invariant finite range rational section",
        "regular homogeneous fixed point with nonzero Laurent determinant and absolutely continuous cone inputs",
        "two complete apertures of radius R",
        "joint density outside gaps or monomial velocity residuals of order R plus one",
        "identically singular derivative symbol",
    )
    yield (
        "recordband",
        "bandline",
        "indefinitely repeated exact diffuse label on positive probability",
        "bounded apertures and countably many fixed reads under the pair density hypotheses",
        "visited centers",
        "one bounded tube with rational physical velocity opposite the transpose exponent",
        "arbitrary sublinear aperture growth",
    )
    yield (
        "recordband",
        "bandmode",
        "linearized transpose dynamics",
        "nonzero compact covector returning up to translation and scalar gain",
        "monomial power eigenvalue",
        "equivalent for the linearization, insufficient for the nonlinear law as shown by the cubic control",
        "nonlinear sufficiency from a blank linearization",
    )
    yield (
        "recordband",
        "bandtest",
        "single-site Laurent comparisons",
        "gaps one through twelve on four diagnostic symbols",
        "exact row defects",
        "half-speed and Jordan shifts plus both cubic backgrounds retain the shared lag exception",
        "native circuit experiment",
    )

    yield (
        "recordfront",
        "frontrecord",
        "resolved nonlinear preturn field on the infinite lattice",
        "fixed labels and references with absolutely continuous finite-cone signal data",
        "two endpoint snapshots of radii r and s",
        "joint density at every gap beyond the smaller of r+(39s+25)/11 and its reversal",
        "singular signal preparation",
    )
    yield (
        "recordfront",
        "fronttrack",
        "exact records under the two-endpoint density bound",
        "bounded apertures, unbounded displacement and countably many fixed readers",
        "common measurable label",
        "diffuse exact records cannot persist with positive probability",
        "continuously supplied personal parameter",
    )
    yield (
        "recordfront",
        "frontcheck",
        "auxiliary linearization at zero of fixed algebraic branches",
        "idle and six directions with quiet or continued active expression",
        "13 exact pivot checks",
        "forward conorm above 0.1 and corrected mean increment below 0.56",
        "negative activation used as a physical turn",
    )

    yield (
        "fullcone",
        "conewidth",
        "two translated complete two-slot snapshots on embedded cones",
        "finite apertures with axial lengths m and n",
        "generic joint row rank",
        "full if twice the gap exceeds m+n, or at equality unless centers match on that axis and both lengths are odd",
        "adding displacement to the time gap",
    )
    yield (
        "fullcone",
        "conetrack",
        "finite sequence of complete side m cubes",
        "adjacent gaps at least m and coordinate speeds at most one on embedded cones",
        "generic joint codimension",
        "three real dimensions per stationary odd equality gap and no other losses",
        "rank inferred from pairwise ranks alone",
    )
    yield (
        "fullcone",
        "conecore",
        "stationary complete side m snapshots with an exterior collar",
        "regular nonlinear passages at arbitrary positive gaps",
        "joint derivative codimension",
        "sum three times the two core volumes per gap after stripping floor and ceiling half-gap layers respectively",
        "wrap identifications in the cone",
    )
    yield (
        "fullcone",
        "conelabel",
        "complete stationary or full-rank pairs",
        "absolutely continuous cone law and positive mass of agreement",
        "common measurable label given shared core",
        "conditional law atomic, unconditionally atomic for full rank",
        "unconditional atomicity inferred from nonempty shared core",
    )
    yield (
        "fullcone",
        "coneyield",
        "fixed bounded histories supplied by enlarged complete snapshots",
        "uniformly diffuse first reads, bounded occupancy and speed, persistent tracks, fixed finite menu and embedded cones",
        "initial relative entropy per site at positive yield",
        "diverges at vanishing tolerance, at least logarithmically under power concentration",
        "unlimited memory or data-selected unbounded menus",
    )
    yield (
        "fullcone",
        "conecheck",
        "finite algebraic checks only",
        "free scalar rank panel and specialized rational curve paths",
        "modular ranks and offsite determinant",
        "1440 vacuum cases and 18 nodal panels with stationary odd boundary losses retained",
        "nonlinear population experiment inferred",
    )

    yield (
        "localrecord",
        "localrecord",
        "two local carrier pairs on a finite causal input block",
        "fixed apertures and displacement, gap at least three, uniformly diffuse first read under product volume",
        "local success volume over arbitrary later readers",
        "vanishes with tolerance by the projected endpoint law",
        "reader given scalar slots",
    )
    yield (
        "localrecord",
        "localages",
        "bounded speed persistent tracks and consistent overlapping counts",
        "occupancy at most A, at least alpha nT visits and at most alpha nT/12 contiguous tracks",
        "distinct paired center times",
        "at least alpha nT/(2A) paired starts at bounded gaps of at least three",
        "unlimited one visit replacements",
    )
    yield (
        "localrecord",
        "localyield",
        "guarded finite worlds with embedded local blocks",
        "fixed positive space-time density and uniform vanishing volume bound for the union of allowed local tests",
        "initial product volume of extensive successes",
        "disjoint packing and time averaging avoid a horizon factor",
        "unbounded data-selected reader menu",
    )
    yield (
        "localrecord",
        "assemblyentropy",
        "initial law relative to six-coordinate product box volume",
        "bounded relative entropy per site and fixed density with uniformly diffuse local reads",
        "unconditional probability of guarded extensive success",
        "vanishes with tolerance, while a probability floor requires divergent information per site",
        "conditioning on arbitrarily rare survival",
    )
    yield (
        "localrecord",
        "assemblycount",
        "exhaustive track and packing controls",
        "ten-place ternary words, periodic line subsets and three mark lengths",
        "finite pair and union bounds",
        "binary bounds exceed one while quarter-probability controls are nonvacuous",
        "treating counting controls as clock observations",
    )

    yield (
        "carrierpatch",
        "carrierlocal",
        "four observed carrier arrays on an unwrapped cube of radius R",
        "interior middle lengths at least m and vector error at most m/2",
        "center scalar errors from zero boundary inversion",
        "noise bounded by 8 and 32 times error over m plus aperture terms 3u and 9u divided by cosh(R acosh 3)",
        "unrestricted zeros in the interior",
    )
    yield (
        "carrierpatch",
        "carriermiss",
        "matched cost and charge within each pair at each radius",
        "opposite checkerboard scalar profiles with opposite lag on a larger cell",
        "indistinguishable carrier patch and unequal center scalars",
        "worst case aperture decay base 3 minus square root of 8 is sharp",
        "fixed numeric totals assumed across growing volumes",
    )
    yield (
        "carrierpatch",
        "carrierpatch",
        "independent 125-row solve from continuous five-cube histories",
        "seed 826031 with dense middle carriers above the numerical floor",
        "11 current and 10 lag arrays plus blank control",
        "errors below 8.35e-13 and 8.22e-13 with literal zero test failure retained",
        "inversion certified by any nonzero floating value",
    )

    yield (
        "chargeframe",
        "clockselect",
        "two co-carried streams calibrated by the full carrier pair at fixed totals",
        "positive conditional volume floor on eligible levels, sufficiently long consistent count windows",
        "pair concentration of log calibration ratios",
        "a uniform diffuse spread cannot persist as errors and increment-to-count ratio vanish",
        "calibration using additional scalar memory",
    )
    yield (
        "chargeframe",
        "clockselectlaw",
        "carrier-based personal term plus a fixed scalar mean profile",
        "nonzero rational derivative, positive volume floor and overlapping bounded-increment counts on eligible levels",
        "absolute log rate discrepancy",
        "error plus increment-to-count ratio has a positive floor",
        "profile refitted to each history",
    )
    yield (
        "carrierrecord",
        "carrierrecord",
        "two carrier pairs at fixed totals",
        "gap at least three on eligible levels and a common exact label on positive volume",
        "conditional common read distribution",
        "only atoms survive, with a local yield power bound under power concentration of the first read",
        "common diffuse label inferred at gap two",
    )
    yield (
        "carrierrecord",
        "carrierinverse",
        "finite periodic carrier history at fixed totals",
        "two nonvanishing interior arrays and noncentral lag in the open chart",
        "scalar slots and next carrier",
        "four consecutive arrays recover the state while three generically leave a lag sphere",
        "zero middle carrier admitted for division",
    )
    yield (
        "carrierrecord",
        "assemblecost",
        "volume preserving guarded assembly on eligible joint surfaces",
        "fixed absolutely continuous initial law and prescribed observation ages",
        "yield for fixed diffuse read in boundedly many shrinking bands",
        "yield vanishes with observed volume at prescribed ages",
        "unbounded precision-dependent adaptive waiting",
    )

    yield (
        "chargeframe",
        "chargefiber",
        "fixed H and Q on a connected finite periodic section",
        "hold both carrier slots with nonzero total slot inner product",
        "scalar comparison chart",
        "2n minus one scalar coordinates translate at fixed totals and preserve conditional volume",
        "zero slot inner product in this chart",
    )
    yield (
        "chargeframe",
        "chargelabel",
        "two scalar comparison frames at fixed carriers and totals",
        "gap one or two sections",
        "shared carrier or local determinants",
        "gap one keeps the shared carrier and gap two keeps det(z0,Pz0-l0) sitewise",
        "arbitrary gap of at least three",
    )
    yield (
        "chargeframe",
        "chargemix",
        "Lie algebra of scalar comparisons at fixed H and Q",
        "gap at least three on generic regular levels or zero Q and positive H, almost everywhere",
        "state rank under compositions",
        "rank 6n minus two on a connected finite cell with at least two sites",
        "rank inferred for every specified nonzero Q and H",
    )
    yield (
        "chargeframe",
        "chargeread",
        "scalar mean profile increments in each comparison frame",
        "fixed nonzero rational derivative on its regular domain under the two-frame mixing hypotheses",
        "state plus accumulated increment",
        "lifted rank 6n minus one almost everywhere",
        "arbitrary nonsmooth profile",
    )
    yield (
        "chargeframe",
        "chargecheck",
        "modular differentials and leading symplectic generators",
        "nine finite reset panels and four reduced layouts for carrier jets",
        "direct tangent and bracket ranks",
        "483 direct ranks and 24 jet controls including short-gap deficits",
        "direct tangent sum assumed equal to Lie span",
    )

    yield (
        "clockreturn",
        "windowrate",
        "consistent additive counts in overlapping T-section windows",
        "fixed bounded chart and triple mass, T at least N+2, counts at least m with increments in [0,K]",
        "transport of log count between matched shifts",
        "extra error at most 2K(N+1)/m per comparison preserves the fixed nonzero scalar slope obstruction as K/m tends to zero",
        "fresh counters changing subsequent events at each start",
    )
    yield (
        "clockreturn",
        "windowphase",
        "two independently calibrated counts sharing each trip with elapsed amount free across alternatives",
        "regular fixed charge, positive triple mass floor, overlapping streams, calibration log ratio drift at most u and within-trip discrepancy at most e",
        "independent pairs of log calibration ratios on triple starts",
        "positive pair concentration within (2L+2)e+Lu+4LK(N+1)/m for a finite word length bound L",
        "requiring only equal raw counts without retaining calibration",
    )

    yield (
        "clockreturn",
        "clockmargin",
        "volume preserving conjugate shifts and symmetric triangular sampling",
        "positive mass b in a bounded enlarged chart of volume V with d labels",
        "commuting rectangles and retained word paths",
        "rectangle mass at least b^4/V^3 and at least half the mass retains per-label probability b/(4dV) or greater",
        "arbitrary singular sampling of shift lengths",
    )
    yield (
        "clockreturn",
        "clockscatter",
        "persistent log rates tested by a common shift of both scalar slots",
        "fixed trapped cell, positive triple mass floor, fixed shift radius, fixed weights summing to one and C1 profile of nowhere zero slope",
        "mass of comparisons above an absolute error tolerance",
        "positive tolerance and failure mass uniform over measurable rates and eligible sets",
        "refitting the profile separately for each launch",
    )
    yield (
        "clockreturn",
        "clockcompare",
        "two persistent clocks compared under the same launch shifts without a prescribed response",
        "regular fixed charge, trapped volume, fixed shift radius and positive triple mass",
        "log rate ratio on successful triples",
        "exact agreement forces a countable distribution and small failure mass forces positive pair concentration within a constant times tolerance",
        "diffuse unconditional ratios across different charges",
    )

    yield (
        "clockreturn",
        "clockreturn",
        "two triples of consecutive scalar shifts",
        "finite connected periodic cell, any fixed positive center gap, generic regular fixed charge",
        "transported local q and J tangents",
        "projected rank 2n minus one gives full derived rank 6n minus one",
        "same center twice",
    )
    yield (
        "clockreturn",
        "clockvisit",
        "invariant persistent log rate and common C1 mean response with nonzero derivative",
        "bounded forward trapped population with absolute continuity in volume or regular fixed charge",
        "upper asymptotic fraction of successful launch times",
        "at most two thirds almost surely by exclusion of consecutive triples",
        "singular population",
    )

    yield (
        "clockshift",
        "rateshear",
        "three conjugate scalar shifts",
        "regular local slots with separated poles",
        "residue and bracket rank",
        "four derived directions per site at fixed local q and J",
        "coincident homogeneous poles",
    )
    yield (
        "clockshift",
        "clockshift",
        "four consecutive scalar shift frames",
        "generic regular fixed total charge slice",
        "derived horizontal distribution",
        "rank 6n minus one almost everywhere",
        "singular charge point",
    )
    yield (
        "clockshift",
        "clockspan",
        "rational word differentials",
        "two reduced cells and selected 27-site controls",
        "endpoint rank with four shift sums",
        "full four increments in the regular witnesses with deficient controls retained",
        "rank claimed for every word",
    )
    yield (
        "clockshift",
        "ratechoice",
        "measurable invariant log rate",
        "common four frames on positive volume with constant shifts or C1 mean profiles",
        "response along endpoint fibers",
        "nonzero constant slopes excluded and profile derivatives vanish almost everywhere on eligible states",
        "one successful shift frame alone",
    )

    yield (
        "renewmemory",
        "renewmemory",
        "stationary finite-error law with nonresonant rate",
        "independent conditional draws given the same old rotation phases",
        "lower density of future count mismatches",
        "positive almost surely, excluding countable menus even up to zero-density errors",
        "arbitrary chosen pairs",
    )
    yield (
        "renewmemory",
        "turnretain",
        "supplied independent rotation and wrap counter",
        "six prescribed initial phase separations",
        "first differing wrap and both accumulated counts",
        "a separation of 1/65536 gives six differences and equal totals through 131072 steps",
        "frequency generated by the native circuit",
    )

    yield (
        "reassembly",
        "reassembly",
        "free parity carrier on a finite periodic cell",
        "alternating y sign, opposite parity lags and zero scalar",
        "two local carrier slots",
        "an empty relay refills and strict finite events recur within tolerance",
        "generic perturbed scalar state",
    )
    yield (
        "reassembly",
        "rebuildread",
        "four sparse launch sites on the period-four z axis",
        "signed weights cancelling both x paths",
        "neighbor current at section two",
        "the relay alone supplies 1/32 in launch units",
        "additional z copy",
    )
    yield (
        "reassembly",
        "rebuildtime",
        "matched phases with unequal modal amplitudes",
        "paired signs of 7/8 and 13/16 with zero lag",
        "receiver return and next positive crossing",
        "return at 24 then crossing at 26 or 28 throughout the retrospective interval",
        "identical full histories",
    )
    yield (
        "reassembly",
        "rebuildcheck",
        "five native updates per section on the lifted periodic cell",
        "one occupied timing class with calibrated reference rails",
        "integer recurrence against finite records",
        "9924 saved values agree within 1e-12 in recorded units",
        "direct side-two wiring",
    )

    yield (
        "eventclock",
        "eventclock",
        "integer event counts on compact deterministic state",
        "positive fraction of bounded prefix errors with limiting continuity",
        "conditional lower median",
        "stationary error transfer supplies an eigenphase",
        "isolated good endpoints",
    )
    yield (
        "eventclock",
        "eventlimit",
        "stationary transfer over a rotating base",
        "conditional phase support bounded by h or all resonances excluded",
        "conditional Fourier coefficients",
        "resonance of order at most h or conditional uniformity respectively",
        "finite observation window alone",
    )
    yield (
        "eventclock",
        "eventrank",
        "fixed finite carrier levels across a connected interval",
        "smooth rate through order of level count and bounded alternatives",
        "offset derivatives",
        "one rational winding vector throughout interval",
        "pointwise frequency only",
    )
    yield (
        "eventclock",
        "eventmemory",
        "planted divide-by-five counter",
        "five initial residues",
        "first firing times",
        "five distinct wrap schedules",
        "unobserved physical memory",
    )
    yield (
        "eventclock",
        "eventcheck",
        "planted irrational threshold rotation",
        "integer replay over finite prefixes",
        "discrepancy and wrap counts",
        "bounded errors occur at selected endpoints",
        "asymptotic frequency inferred from sample",
    )

    regular = "weak fixed reciprocal cell, connected offset interval, continuous leading preparations, mean increment O(r²), regular phase and signed increment on the joint window closure"
    yield (
        "clockrank",
        "windrate",
        regular,
        "use bounded local lags or one fixed cycle of a continuous finite covering with uniform transfer",
        "mean signed advance over floor(r^(−1/3)) sections",
        "constant plus fixed winding combination of carrier angles, rational coefficients allowed on finite covers",
        "switch covering cycles independently at each setting",
    )
    yield (
        "clockrank",
        "clockrank",
        "distinct ordered carrier levels and ordered offsets strictly inside cosine domain",
        "form successive earlier-minus-later angle differences at m+1 settings",
        "m by m matrix",
        "strictly positive determinant from integrated exponential minors",
        "assume positive determinant guarantees good conditioning",
    )
    yield (
        "clockrank",
        "clockmatch",
        regular,
        "compare nonzero rest-normalized rates at rest and m more settings for m union levels",
        "normalized signed winding by carrier level",
        "agreement forces equal normalized coefficients and constant, nonconstant response requires a shared level",
        "infer individual hand contributions from net winding",
    )
    yield (
        "clockrank",
        "clockeven",
        "two-site scalar difference of the parity beat",
        "identical receiver initialization for either offset sign",
        "differentiable limiting rate based on that record alone",
        "rate is even and has zero slope at zero",
        "supply the sign of the applied field to the receiver",
    )
    yield (
        "clockrank",
        "clockmetricrank",
        regular,
        "nonzero limiting rest rate at algebraic offset with common scalar units across the two size limits",
        "fractional field slope in the limit",
        "cannot equal a nonzero algebraic value including −4/3 at zero",
        "infer a uniform positive gap for arbitrary device complexity",
    )
    yield (
        "clockrank",
        "clockwidth",
        "weak fixed reciprocal cell with scaled carrier pair norm bounded below",
        "hold both carrier slots fixed across offsets, bounded scaled nonconstant data and mean increments O(r²)",
        "initial mean separation for two launches admissible through n steps",
        "at most C(r+exp(−c r n)), indefinite diameter O(r)",
        "adjust the carrier pair separately for each offset",
    )
    yield (
        "clockrank",
        "clockexit",
        "reduced parity cell at five settings",
        "planted nonlinear phase and separate guard trials",
        "finite rate discrepancy, exit indices and inverse matrix norm",
        "rate errors below .16/N, all tested nonzero guard offsets exit by 3/r, inverse norm above seven million",
        "deduce indefinite survival at zero from the finite trace",
    )
    emission = "8 by 2 by 2 reciprocal cell, opposite parity carrier patterns A and B, zero carrier lag and initially blank receiver"
    yield (
        "jointbeat",
        "jointbeat",
        emission,
        "zero scalar lags and equal real inputs of amplitude r, compare opposite sign, solos and quadrature",
        "second scalar reading and receiving carrier feedback",
        "joint signs give ±r²(10−r²)/(128(1−r²)(1−r²/16)), each solo and quadrature stay silent",
        "infer that either input needs the other to persist",
    )
    yield (
        "jointbeat",
        "beatjoint",
        emission,
        "equal positive launches at zero scalar, diverging windows o(r⁻²)",
        "scaled scalar cosine coefficient at angle .03763837129",
        "a recurring component near .14927468 separates from neighboring lines",
        "claim a fixed-amplitude infinite-time spectral line",
    )
    yield (
        "jointbeat",
        "handread",
        "separate 4 by 2 by 2 cell with prepared scalar pair",
        "read 34 samples at an initially blank neighbor with optional carrier",
        "fit two free cosines without supplying their values",
        "two distinct cosine levels .25 and .75 are recoverable in the small amplitude limit",
        "infer spontaneous generation of both scalar levels",
    )
    yield (
        "jointbeat",
        "tickspan",
        emission,
        "equal scalar offsets of magnitude r^(1/4) in both slots over floor(r^(−1/3)) sections, nonzero real cross product",
        "fixed linear scalar read retaining rest line or two-site half-difference",
        "two branches split with opposite slopes and identical limiting spatial profiles, unordered under offset reversal",
        "assign the offset sign from the two-site difference alone",
    )
    yield (
        "jointbeat",
        "jointtrace",
        emission,
        "18 reduced histories and separate scaled offset checks",
        "fitted beat and seven prescribed-frequency Hann readings",
        "shifted errors below .000022 including unequal inputs, unshifted opposite-sign cancellation misses retained",
        "assume raw rail precision at amplitude 2^(−48)",
    )
    resonant = "standing two-level reciprocal carrier on 4 by 2 by 2 with prescribed scalar harmonic and both lags"
    yield (
        "beatrecord",
        "beatclass",
        "fixed 2m by 2 by 2 periodic cell with even m",
        "small data, alternating y carrier, y-independent scalar and stated half-cell symmetries on both stored times",
        "scalar mean and energy norm",
        "exact zero mean and smallness in both directions within the symmetry class",
        "infer stability to arbitrary changes in the scalar mean",
    )
    yield (
        "beatrecord",
        "beatresponse",
        resonant,
        "scale amplitudes by r and compare over fixed bounded intervals in rn",
        "mean divided by r and its launch sensitivities",
        "fourth-order averaged response includes 8/225 carrier feedback and the phase-dependent resonant term",
        "drop the uniform scalar harmonic in the derivative",
    )
    yield (
        "beatrecord",
        "beatkick",
        resonant,
        "add a fixed nonzero scaled mean to both scalar times at identical H and Q, detuned or cos(2α) nonnegative or negative with g²|cos(2α)| at most 774/125",
        "admissibility as r tends to zero",
        "eventual exit for sufficiently small r depending on the kick",
        "assert exit for every arbitrarily small kick at fixed r",
    )
    yield (
        "beatrecord",
        "beatrecord",
        resonant,
        "99 reduced histories at three scales, corrected and rejected feedback predictions",
        "1584 tangent readings and late relative errors",
        "corrected linear calculations agree independently, worst observed resonant relative error still above .29 at slow time four on the finest grid",
        "infer stabilization from a short reduction in gain",
    )
    beats = "weak reciprocal section on a fixed periodic cell with bounded scaled data"
    yield (
        "beatbalance",
        "beatbalance",
        beats,
        "complete bounded history with carrier action floor throughout and no active simple quartet crossing within the specified O(r) windows",
        "phase-weighted action feedback",
        "arbitrarily close starts at identical H and Q leave the guard",
        "declare a crossing sufficient for stabilization",
    )
    yield (
        "beatbalance",
        "beatvolume",
        beats,
        "bounded density in all scaled coordinates and carrier action floor at launch",
        "volume of forward survivors",
        "O(r³) upper bound by summing the widths of strips away from simple crossings",
        "condition on a single fixed scalar mean",
    )
    yield (
        "beatbalance",
        "beatphase",
        "synthetic geometric phase sums",
        "simple crossing, detuned, tangent and identical phases at five scales",
        "phase approximation and feedback",
        "zero feedback for identities, order-one feedback at the sampled simple crossing",
        "infer a native growth rate from synthetic sums",
    )
    bound_clocks = "small positive-branch minimizing rotations on the infinite reciprocal lattice with fixed reference rails"
    yield (
        "clockfamily",
        "stablecost",
        bound_clocks,
        "fix scalar at infinity a in [0,.01] and measure relative to that boundary",
        "energy topology and continuum binding coefficient",
        "minimizing sets remain orbitally stable and the coefficient scales as b³/(1−b²)^(3/2) at b=.5+2a",
        "vary the boundary in time and assume fixed-boundary stability",
    )
    yield (
        "clockfamily",
        "bindingratio",
        bound_clocks,
        "compare independent equilibria at zero and fixed positive boundary up to .01",
        "own-rest calibrated stationary rates at q and 2q",
        "fractional responses differ at order q²",
        "infer a derivative of a uniquely selected branch",
    )
    yield (
        "clockfamily",
        "rawstep",
        bound_clocks,
        "add the same small compact plateau to both scalar slots across each fixed read cone, preserving carrier and lag",
        "first and triangular-window fractional deficit slopes at a maximum",
        "the two charges split at order q² with symmetric steps o(q) or one-sided steps o(q²) within stability tolerance",
        "extend the fixed read estimate indefinitely",
    )
    yield (
        "clockfamily",
        "clockloop",
        bound_clocks,
        "use independent timing residues or disjoint preparation cones on one residue",
        "simultaneous adjacent phase records",
        "independent product stability for all times, shared field agreement over prescribed finite windows with growing preparation",
        "infer a permanently interacting stable pair",
    )
    yield (
        "clockfamily",
        "clockmotion",
        "frozen linear reciprocal dispersion at zero and corner",
        "remove the fixed spatial pattern and retain the principal temporal angle",
        "comoving kinetic and field coefficients",
        "kinetic signs differ while both field coefficients are positive",
        "remove a temporal half turn as well",
    )
    yield (
        "clockfamily",
        "clockfilter",
        "planted linear oscillators with both hands",
        "compare first, box and triangular slopes for three angles at widths 3,6,12",
        "18 records and exact weight identities",
        "triangular weights remove the transient and its first angular derivative at π/3",
        "claim a finite lattice minimizing profile was measured",
    )
    clocks = "fixed finite reciprocal cell, complete admissible weak history with bounded scaled data and uniformly positive scaled carrier action"
    yield (
        "clockbalance",
        "clockresponse",
        "principal positive elementary phase on a frozen scalar background",
        "compare the same scalar units with cosine c between −.36 and .61",
        "negative fractional frequency derivative",
        "2/(acos(c) sqrt(1−c²)) has derivative above .1 in c",
        "subtract a common half turn before calibration",
    )
    yield (
        "clockbalance",
        "clockselection",
        clocks,
        "uniformly small action-weighted variance of the principal fractional responses and sufficiently small r",
        "mean balance and spectral spacing",
        "one fixed spatial eigenvalue level stays near zero shifted cosine and off-level action stays small",
        "assume a uniform spacing across growing cells",
    )
    yield (
        "clockbalance",
        "clockdefect",
        clocks,
        "maintain sufficiently small response variance at every section",
        "admissibility under close physical perturbations",
        "arbitrarily close launches at identical H and Q eventually leave the paired guard without requiring a periodic return",
        "infer exit from one instant of small variance",
    )
    yield (
        "clockbalance",
        "clockpair",
        "frozen mode records and sampled signed triples",
        "recover principal response using adjacent coefficients with hand mixtures",
        "45 records and 9600 sampled triple gaps",
        "frozen slopes match and sampled gaps exceed .2",
        "derive a numerical instability threshold from these samples",
    )
    inventory = "positive normalized inertia shares, complete source accounting, transfer of averaged coefficients to distant emitters, linear factorization and reciprocal impulses after medium accounting"
    yield (
        "sourcebalance",
        "sourcebalance",
        inventory,
        "balance every channel in both tested geometries",
        "inertia-weighted mean of each acceleration column",
        "every nonzero column has both response signs",
        "infer reciprocity while ignoring medium recoil",
    )
    yield (
        "sourcebalance",
        "responsegap",
        inventory,
        "bound source imbalance times gain, factorization errors and impulse asymmetry jointly by η",
        "common response g within ε on fraction 1−f of inertia, f positive",
        "missing fraction contributes at least max(0,(1−f)max(0,|g|−ε)−η)²/f to the weighted second moment",
        "discard response gain when charging source imbalance",
    )
    yield (
        "sourcebalance",
        "sourceextent",
        inventory,
        "fix source rank r and same-geometry reciprocity, measure both weighted nulls and independent shares",
        "symmetric response freedom and doubly differenced readings",
        "r(r+1)/2 free entries before readings, weighted double centering recovers absolute entries",
        "normalize from the withheld absolute entry",
    )
    yield (
        "sourcebalance",
        "sourcewindow",
        "reciprocal graph on a finite periodic cell",
        "triangular time weights on 2N steps with mean scalar bounded by u",
        "weighted half-drive and scalar endpoints on 4200 native windows",
        "absolute mean bound 2u/N² with finite endpoint residual below 2e−17",
        "infer channel balance per unit inertia on arbitrary dilute sequences",
    )
    bands = "four smooth envelopes of the reciprocal lattice in the infinite-space slow limit"
    yield (
        "crossfall",
        "valleyforce",
        bands,
        "measure symmetric boosts on isolated components and response to a common scalar gradient",
        "inertia per unit power and force calibration",
        "inertias 6 and 15/4, responses 1/3 and −4/15 independent of hand",
        "impose equal accelerations by one change of field units",
    )
    yield (
        "crossfall",
        "valleycenter",
        bands,
        "allow independent preparations of all four components without external field",
        "vanishing weighted dipole acceleration on all pair tests",
        "rank three on four weights fixes inertial ratios, while proportional hands can mimic cancellation by tuned signed fractions",
        "identify the unique weights from proportional hands alone",
    )
    yield (
        "crossfall",
        "crossfall",
        bands,
        "one ground profile per spatial kind with separation R and velocities scaled by inverse square root of R, mesh limit first",
        "centers and deboosted defects over bounded orbital times",
        "unlike bodies stay near ground sets and follow repulsive point motion without bound orbits in this limit",
        "infer perpetual repulsion at fixed lattice scale",
    )
    yield (
        "crossfall",
        "valleyratio",
        bands,
        "one hand at each center, balanced leading scalar monopole",
        "corner to smooth power, absolute charge, energy and inertia",
        "ratios 2, √5, 5/2 and 5/4 respectively",
        "force the same charge ratio for arbitrary mixtures of both hands",
    )
    yield (
        "crossfall",
        "bandcheck",
        "reduced periodic slabs with both transverse parities",
        "test opposite initial gradients for single and joint bands at four scales",
        "48 evolutions against an independent recurrence",
        "maximum projected slot error below 1e−16 and normalized response discrepancy below 1e−8",
        "treat finite slab checks as localized orbital trials",
    )
    valley = "infinite reciprocal lattice, exact paired references, smooth rapidly decreasing envelopes at zero and the full corner with both hands, scale h²"
    yield (
        "twovalley",
        "twovalley",
        valley,
        "prepare equal Poisson field lags and the two modulated carrier slots",
        "fixed bounded slow times h² n",
        "four coupled envelopes converge in scaled square norm and uniformly, with source signs set by spatial band and raw circulation sign d ε",
        "use a fixed periodic box including scalar DC",
    )
    yield (
        "twovalley",
        "valleyzero",
        valley,
        "start both scalar lags at zero",
        "scaled scalar on compact spatial regions away from initial slow time",
        "free scalar startup leaves locally and the carrier limit is unchanged",
        "require uniform field convergence through the initial layer for nonzero Poisson data",
    )
    yield (
        "twovalley",
        "valleycheck",
        "prescribed local four-mode jets",
        "compare one section with and without scalar cross harmonics at five inverse scales",
        "successive carrier and scalar residual ratios",
        "corrected ratios between 13 and 19, omitted scalar ratios between 3 and 5",
        "infer a full trajectory convergence rate",
    )
    yield (
        "cornerbind",
        "cornerbind",
        "infinite anchored reciprocal lattice at sufficiently small h",
        "use a common maximizing shape for the two isolated rotations",
        "Euler equations and signed scalar source densities",
        "exact localized rotations with opposite source and field at either hand",
        "superpose at overlap and assume exact independent rotations",
    )
    yield (
        "cornerbind",
        "cornerprofile",
        "same constrained maximizing shape across bands",
        "translate and take a subsequence as h tends to zero",
        "normalized profile and isolated integrated budgets",
        "continuum optimizer has squared norm 3/4 and corner to center absolute charge and energy ratios tend to √5 and 5/2",
        "infer orbital stability of the alternating solution",
    )
    cycle = "fixed reciprocal periodic cell, bounded weak scaled variables and carrier pair norm bounded below, complete relative return after p sections up to translation and phase"
    yield (
        "cycleescape",
        "cyclemult",
        cycle,
        "take sufficiently small r and pr, including growing periods with pr tending to zero",
        "linear return after undoing the symmetry",
        "a multiplier has modulus at least 1+c pr with positive c depending on cell and bounds",
        "extend to arbitrary growth of the period",
    )
    yield (
        "cycleescape",
        "cycleescape",
        cycle,
        "for sufficiently small r and pr, perturb at exactly equal H and Q",
        "scalar mean at return sections",
        "arbitrarily close preparations depart in the physical mean at a tolerance depending on the cycle",
        "claim a common departure size across amplitudes",
    )
    yield (
        "cycleescape",
        "cyclecheck",
        "reduced 4 by 4 by 2 cell, nodal and rotating examples",
        "undo phase or translation for both hands at three scales",
        "24 physical 192-dimensional return derivatives",
        "all show expanding multipliers and nonzero scalar mean projection",
        "infer nonlinear fixed-total instability from finite matrices alone",
    )

    weak = "reciprocal exact section, fixed periodic cell, bounded scaled launch box as amplitude r tends to zero"
    yield (
        "meanescape",
        "meanflight",
        weak,
        "track dynamic scalar mean and scaled velocity over bounded slow time before exit",
        "averaging error and derivative at fixed actions",
        "O(r) error with force derivative at least four times total action for either circulation hand",
        "extend finite slow time accuracy to all sections",
    )
    yield (
        "meanescape",
        "meantrap",
        weak,
        "require survival in both time directions",
        "scaled velocity and raw action force for carrier pair power N",
        "velocity O(r) and force O(r sqrt(N))",
        "require the velocity bound for every one-sided start",
    )
    yield (
        "meanescape",
        "meanvolume",
        weak,
        "use bounded scaled density, or the stated conditional density on each slice",
        "survival probability upper orders",
        "O(r squared) forward in full volume or bilateral at fixed mean, O(r) forward with small scaled velocity and conditional carrier density",
        "apply full-volume forward rate to arbitrary velocities on fixed mean slices",
    )
    yield (
        "meanescape",
        "nodalclock",
        weak,
        "use complementary cosine carrier and sine scalar patterns at (pi/2,pi/2,pi) with true lags",
        "temporal period and exchange",
        "exact period four with changing scalar and zero exchange, cell mean charge r squared over two",
        "infer a stable interacting population",
    )
    yield (
        "meanescape",
        "meancheck",
        "reduced 4 by 2 by 2 reciprocal section with moving scalar modes",
        "ten preparations at six scales stopped at absolute mean .04 or slow time 2.5",
        "comparison of sampled mean and velocity to independent recurrence and integrated reference",
        "1980 trace samples checked, finest peak mean errors below .00001505",
        "estimate asymptotic survival probability from this panel",
    )

    guarded = "exact reciprocal section in the positive paired guard"
    yield (
        "chargefloor",
        "sourcefloor",
        guarded,
        "take a periodic cell or anchored finite-energy infinite lattice with nonzero Q",
        "instantaneous integrated scalar source",
        "at least 8 times (sqrt(18907/6050) |Q| minus H) at each valid step",
        "infer positive source separately at every site",
    )
    yield (
        "chargefloor",
        "chargefloor",
        guarded,
        "use a finite periodic cell and section totals",
        "second difference of the bounded scalar observable",
        "at least 19 |Q|/sqrt(110) minus H, bounding residence for positive deficit",
        "impose the periodic residence bound on one anchored body in infinite space",
    )
    yield (
        "chargefloor",
        "chargebulk",
        guarded,
        "average a bounded infinite history over expanding spatial cubes and increasing durations",
        "limiting energy and signed circulation densities",
        "energy density at least 19/sqrt(110) times absolute signed mean circulation",
        "replace absolute signed mean by mean absolute local circulation",
    )
    yield (
        "chargefloor",
        "orbitbox",
        guarded,
        "periodic cube with leading totals and duration of one dilute same-hand circular binary period",
        "necessary side lengths in orbital radii in the lower limit",
        "above 9.453324 from mean T and 12.340361 from convexity, above 23.109319 with initial scalar energy o(H) and vanishing initial RMS field",
        "deduce orbit fidelity from the side bound",
    )
    yield (
        "chargefloor",
        "uniformexit",
        guarded,
        "uniform reduced starts at amplitudes 2^-7 through 2^-16 with pi/3 lag and zero scalar pair",
        "first unsafe intermediate contrast in ten controls",
        "numerator first at sections 41 through 21131, with finest scaled time near .32243",
        "claim a native simulation beyond the unsafe row",
    )

    static = "fixed finite reciprocal cell, static scalar pattern with |2F|<6/55, sufficiently small positive space-time mean carrier power r squared"
    yield (
        "staticcell",
        "staticpattern",
        static,
        "use alternating scalar a plus or minus Delta and disjoint signed rotating modes on compatible cells",
        "pointwise source and phase forcing",
        "static field sustained by powers Delta/(2c1) and -Delta/(2c2), with zero phase forcing",
        "deduce that static cancellation requires a constant field",
    )
    yield (
        "staticcell",
        "gapwindows",
        static,
        "allow perturbations with matched H and Q",
        "necessary mean-field windows for possible stability",
        "mean instability outside windows proportional to sup |F-mean F| = O(r squared), also along weak sequences with vanishing normalized phase forcing, with one small-amplitude cutoff for constant fields on this cell",
        "infer stability from membership in an exceptional window",
    )
    yield (
        "staticcell",
        "gapcount",
        "mathematical 4 by 2 by 2 periodic cell, mean in [-3/55,3/55]",
        "compare positive differences and signed sum gaps modulo full turns",
        "distinct exceptional means and crossing pairs",
        "1750 comparisons give 352 crossings at 72 distinct means",
        "transfer this list to arbitrary larger periods",
    )

    cell = (
        "fixed finite reciprocal periodic cell, fixed constant interior F0, |2F0|<6/55"
    )
    yield (
        "neutralcell",
        "celltriad",
        cell,
        "compare signed free carrier frequency differences with the matching scalar wave",
        "three-wave resonance",
        "only identical frequency pairs at zero wave number can resonate",
        "rule out four-wave interactions",
    )
    yield (
        "neutralcell",
        "cellgrowth",
        cell,
        "lift a normalized nonzero neutral history and take sufficiently small positive amplitude r",
        "linear expansion and physical mean over a block of floor(1/r) sections",
        "averaged trace zero and trace square at least eight give expansion observable in the scalar mean within a block",
        "require a universal numerical growth exponent",
    )
    yield (
        "neutralcell",
        "neutralcell",
        cell,
        "take sufficiently weak nonzero neutral history and perturb at matching H and Q",
        "mean scalar departure in the nonlinear section",
        "arbitrarily close same-total starts depart at fixed amplitude even for nonperiodic temporal phases",
        "require a common threshold across cell sizes or patterned scalar backgrounds",
    )

    group = "finite noncollision Newton target, prepared groups of equal leaves, h then inverse R then innermost to outermost split distances tend to zero"
    yield (
        "massgroups",
        "massgroups",
        group,
        "split positive commensurate masses hierarchically and approximate real ratios in a further limit",
        "group centers and velocities",
        "approach prescribed outer paths with equal leading calibration per leaf",
        "derive a preferred elementary mass ratio",
    )
    yield (
        "massgroups",
        "groupclock",
        group,
        "subtract matched isolated internal launches over the same fixed interval and average constituent phase increments",
        "external group rate",
        "inner K+2U averages to 5Gab/(2d) up to O(sqrt(d)) and cancels with its isolated control",
        "subtract mechanical binding energy alone",
    )
    yield (
        "massgroups",
        "groupcheck",
        "Newton point masses only with G=1, outer masses 2 and 1, separation one",
        "split heavy group into equal prograde pair at d=.1,.05,.025 over one outer period",
        "Cartesian and Jacobi controls with isolated subtraction",
        "sampled path and clock errors shrink at these splits toward the circular reference and 7/6",
        "attribute the point-mass trajectories to native lattice states",
    )

    many = "fixed finite equal envelope masses N, prepared reciprocal limit h to zero then R to infinity, bounded collision-free orbital interval"
    yield (
        "manyorbit",
        "manyorbit",
        many,
        "independent center positions, velocities and carrier phases with separated cut and normalized ground profiles",
        "scaled centers and momenta in the continuum envelope",
        "Newton comparison errors O(1/R) without inversion symmetry, with deboosted energy defects O(1/R^2)",
        "claim the same rate for finite mesh dynamics",
    )
    yield (
        "manyorbit",
        "manyclock",
        many,
        "track instantaneous localized masses in each averaged comoving phase read",
        "mass leakage versus orbital clock scale",
        "mass errors O(R^(-3/2)) leave the order 1/R kinetic and companion rate intact",
        "apply cancellation of linear rest-energy changes to unequal individual profiles",
    )

    orbital = "prepared equal-mass orbital limit, fixed R before h tends to zero then R grows, positive length noncollision orbital intervals"
    yield (
        "orbitclock",
        "waveprepare",
        orbital,
        "sample in H1 with edge phase lag and both scalar times at the discrete minimizing potential",
        "scaled energy saturation on fixed slow intervals",
        "strong scaled carrier gradient convergence and demodulated lag difference o(h) in L2",
        "derive saturation from bounded scaled excess alone",
    )
    yield (
        "orbitclock",
        "orbitclock",
        orbital,
        "average individual arguments of spatially weighted lag correlations with measured convective correction",
        "scaled phase residual after isolated binding subtraction",
        "negative orbital average of m speed squared over two plus companion term kappa N over separation in orbital units",
        "infer unaveraged frequency at each lattice site",
    )
    yield (
        "orbitclock",
        "orbitratio",
        orbital,
        "match this phase to shift-free weak proper time with independent signal speed 1/2 and potential zero at infinity",
        "phase deficit divided by calibrated proper-time deficit",
        "3 sqrt(3)/pi for both contributions",
        "exclude every collective clock",
    )
    yield (
        "orbitclock",
        "orbitread",
        orbital,
        "two elapsed-time weighted half-ellipse anomaly arcs and a circle of twice the semimajor axis at shared calibration",
        "rank for offset and separate kinetic and companion coefficients",
        "rank three for 0<e<1 and two at zero eccentricity",
        "recover all three by adding arcs at the same semimajor axis",
    )

    orbit = "reciprocal lattice, mesh h to zero before separation scale R to infinity, inversion-related equal envelope masses N on fixed noncollision orbital intervals"
    yield (
        "pairorbit",
        "pairorbit",
        orbit,
        "prepare opposite boosts of cut and mass-restored ground profiles with either relative sign",
        "centers and distance to translated minimizing set after deboost",
        "centers follow mutual attraction with kappa/m=1/(3 pi), profiles approach the set in envelope H1 and scaled lattice L2",
        "assert indefinite stability at fixed lattice parameters",
    )
    yield (
        "pairorbit",
        "pairperiod",
        orbit,
        "prepare circular data at orbital radius A with perpendicular scaled speed sqrt(N/(12 pi A))",
        "period T using radius or center separation d=2A",
        "T squared times N over A cubed is 48 pi cubed, equivalently 6 pi cubed using d",
        "use the radius coefficient with the center separation",
    )

    mixed = "two extended neutral sign mixtures on compatible reciprocal cells, fixed equal amplitude 0 < r <= .001, positive rails"
    yield (
        "mixedexit",
        "mixedgrowth",
        mixed,
        "linearize on invariant two-pattern carrier and mean plus product scalar with lags",
        "mean growth coefficient after bounded oscillatory coordinate change",
        "first order positive coefficient sqrt(8)/sin(theta) with transformed linear remainder below 720 r^2",
        "assume exact exponential multiplier at finite amplitude",
    )
    yield (
        "mixedexit",
        "mixedexit",
        mixed,
        "take arbitrarily small perturbations inside the transformed growing cone at each fixed r",
        "uniform section norm departure via scalar mean",
        "both mixtures unstable even allowing phase shifts and translations of the reference",
        "infer instability for fixed charge or small anchored energy",
    )

    bulk = "bounded reciprocal section with positive rails, u=6/55, one timing"
    yield (
        "wavebulk",
        "bulkgradient",
        bulk,
        "average over long sections and a periodic cell or growing cubes with positive limiting carrier density",
        "gradient square per carrier power and fraction in P >= r > -1/2",
        "for a=min(4 sup|F|,2u), gradient ratio >=8(1-a) with universal infimum 344/55, fraction <=(1/2+a)/(1/2+r)",
        "infer this fraction bound for a localized cloud of vanishing density",
    )
    yield (
        "wavebulk",
        "bulkneutral",
        bulk,
        "prepare extended equal-radius same-hand modes at P=(1/2,-1/2) or (3/4,-1/2), or a single quarter turn at P=0",
        "pointwise scalar source and spatial mean circulation",
        "zero source and positive circulation with respective gradient ratios 8,7,8",
        "infer spontaneous selection of these backgrounds",
    )
    yield (
        "wavebulk",
        "bulkexit",
        bulk,
        "single constant-modulus neutral quarter turn strictly inside the rails, equal small positive uniform scalar offsets in both slots",
        "departure in uniform section norm",
        "instability, with comparison exit by section 1681 or earlier departure for radius .01 and offset 1e-10",
        "extend to small total energy perturbations or to the two-mode populations",
    )
    yield (
        "gapclock",
        "gapclock",
        "finite algebraic Laurent phase factors, regular temporal roots and invertible rest Hessians, zero shift, algebraic squared axial signal speed",
        "compare even phase rates at opposite small velocities with nonzero rest rate and no additive offset",
        "quadratic proper-time coefficient on one lattice axis",
        "exact agreement excluded for one phase or a fixed rational beat of comoving phases",
        "apply to a separately offset clock",
    )
    yield (
        "gapclock",
        "gaparc",
        "regular parameter arc with algebraic functions for each phase exponential, inverse curvature and signal calibration, arbitrary real constants",
        "use a fixed real linear combination with varying rest gap",
        "open interval of exact quadratic clock agreement",
        "excluded by residues of logarithmic differentials",
        "exclude isolated exact tuning at a constant gap with arbitrary real weights",
    )
    yield (
        "gapclock",
        "gaptune",
        "effective four-slot reflection with cos H=1/2+u(cos k-1), independent speed 1/2",
        "vary supplied u at fixed rest phase pi/3",
        "second and fourth derivatives relative to metric dispersion",
        "unique quadratic tune 3 sqrt(3)/(8 pi), signed fourth derivative difference below -0.17",
        "infer spontaneous native tuning or a uniform positive lower bound on quadratic mismatch",
    )
    kick = "infinite reciprocal lattice, positive small-Q minimizing profile, arbitrary common site phases on both carrier times, scalar pair fixed"
    yield (
        "kickratio",
        "kickcost",
        kick,
        "fix first charge-center displacement v with 4Q|vi| at most b Ai on each axis",
        "minimum excess and phase equality case",
        "sigma b/2 times sum Ai[1-sqrt(1-(4Qvi/(b Ai))^2)], attained only by principal uniform increments modulo global phase",
        "allow larger displacements by choosing nonuniform increments",
    )
    yield (
        "kickratio",
        "kickratio",
        kick,
        "measure three axial cost curvatures at zero displacement and take their harmonic mean M",
        "first slopes in fractional binding epsilon",
        "M c^2/H slope 11 and 3 times 4S/M slope 2 from static slope 13",
        "identify the correction with sustained moving inertia",
    )
    dilute = "infinite reciprocal section, exact references, one timing, small anchored branch, Q=O(h), H-sqrt(3)Q=O(h^3), strong initial scaled L2 carrier limit, h to zero first"
    yield (
        "slowgravity",
        "slowgravity",
        dilute,
        "X=h x, t=h^2 n on bounded slow times, remove pi/3 phase per section",
        "carrier and scalar convergence",
        "strong uniform L2 carrier and weak spacetime scalar with -Delta V=4 density and attractive Coulomb evolution",
        "require strong convergence of all field radiation",
    )
    yield (
        "slowgravity",
        "wavefall",
        dilute,
        "two real smooth radial clouds of positive norms squared Ni in disjoint enclosing balls",
        "initial continuum acceleration via short-time localized centers",
        "toward the other center with magnitude Nj/(3 pi distance^2)",
        "infer microscopic acceleration from one section",
    )
    yield (
        "slowgravity",
        "wavemass",
        dilute,
        "apply opposite spatial twists to the same preparation, each shared by both carrier times",
        "symmetric mean energy increment divided by h^3",
        "limit N |k|^2/16 for scaled wave vector k and squared norm N, giving inertia 6N and response 1/3",
        "deduce exact finite-charge inertia",
    )
    yield (
        "slowgravity",
        "waveclock",
        dilute,
        "interpret rest phase as one common static metric lapse at scalar speed 1/2",
        "compare inferred and dynamical acceleration coefficients",
        "sqrt(3)/pi differs from 1/3 under that calibration",
        "exclude every clock calibration",
    )
    minima = "small positive Q=h minimizing reciprocal profiles on the anchored branch, h to zero, modulo translations"
    yield (
        "slowgravity",
        "bindratio",
        minima,
        "compare source S with minimum H and epsilon=1-H/(sqrt(3)Q)",
        "first relative binding correction",
        "3S/H=1+13 epsilon+o(epsilon) with positive cubic binding coefficient",
        "assign the same correction to boost inertia",
    )
    yield (
        "slowgravity",
        "boundtravel",
        minima,
        "common phase gradient -h m v on both carrier times, scalar untouched",
        "scaled density on bounded slow time intervals",
        "L1 distance to its own translated initial shape tends uniformly to zero",
        "infer indefinite exact lattice travel",
    )
    bound = "infinite reciprocal lattice with exact references and one timing, sufficiently small fixed positive Q, carrier pair squared norm cap 1e-10"
    yield (
        "wavebind",
        "wavebind",
        bound,
        "minimize section cost at fixed Q in the anchored field topology",
        "attainment, compactness modulo translations and temporal phase",
        "minimum below sqrt(3) Q, with localized positive carrier up to common phase and fixed scalar under rotation",
        "assert uniqueness of the minimizing shape",
    )
    yield (
        "wavebind",
        "wavestable",
        bound,
        "nearby starts in carrier square sums, anchored scalar gradient and square-summed time difference",
        "distance to the full minimizing set over all sections",
        "orbital stability including sufficiently accurate compact approximations for each fixed tolerance",
        "deduce attraction or a permanently fixed center for perturbed data",
    )
    yield (
        "wavebind",
        "wavesource",
        bound,
        "rotating minimizer with S the sum of lagged carrier dot products",
        "static scalar tail and source per section cost",
        "leading field 2S/(pi r), S/H strictly above 1/3 tending to 1/3 as Q decreases to zero",
        "require square summability of the scalar itself",
    )
    yield (
        "wavework",
        "wavework",
        "112-coordinate reciprocal graph on the infinite cubic lattice, one occupied timing and exact reference pairs",
        "anchored mean scalar in gradient completion, square-summable lag difference and carriers, initial K at most 1e-8",
        "five-tick exchange, section energy H and signed Q",
        "local antisymmetric balances conserve H and Q with interaction included, K stays below 2e-8 in either direction",
        "apply the anchored infinite-lattice guard to the periodic zero mode",
    )
    yield (
        "wavework",
        "wavecheck",
        "strictly audited relaxed reciprocal graph on a periodic five-cube",
        "seven prepared starts with exact reference initialization and 48 sections per start",
        "raw recurrence, signed field work and two site balances",
        "42000 site updates, raw discrepancy below 1e-14, total and charge drifts below 9e-18 and mixed field work of both signs",
        "infer infinite-volume binding from finite exchange",
    )
    heat = "infinite cubic six-neighbor two-rest scalar average, zero initial field and nonnegative input"
    yield (
        "heatwake",
        "heatprice",
        heat,
        "uniform positive input floor per fixed time window within fixed radius of a bounded-step path",
        "squared field norm after n sections",
        "at least a positive constant times log n even with turns, with the order attained on a prescribed straight path",
        "allow compensating signed sinks",
    )
    yield (
        "heatwake",
        "heatwake",
        heat,
        "constant mass Q per section entirely within fixed radius of nv, fixed speed u positive",
        "rear field at distance R with transverse offset sqrt(R) z and (n−R/u)/sqrt(R) tending to b",
        "R times field tends to (2Q/pi) exp(−2u|z|²) Phi(2u^(3/2)b), fixed nonrear angles decay exponentially and squared norm divided by log n tends to Q²/(pi u)",
        "infer a translating oscillator in the native circuit",
    )
    yield (
        "clockpath",
        "clockpath",
        "infinite prepared scalar clock sector with positive central stock E strictly below 1/900",
        "two weak clocks and two initial free pullbacks focused at L³ with impact L and 2L, fixed axial carrier and amplitudes L^(-2)",
        "coherent near-minus-far phase at L³ plus floor(L/v) with the small branch or modulo 2 pi",
        "limit 2(4E/pi) sin(Omega) [log 2 + asinh 1 − asinh(1/2)] / v for positive free frequency Omega and group velocity v",
        "claim a native interferometer or a fixed signal-to-noise floor",
    )
    yield (
        "clockpath",
        "clockoptic",
        "same two-copy walk with smooth common orthogonal mixing through blank interchange and nonzero first variation",
        "positive source, rest-difference clock and calibrated phase test, packet limit first at fixed carrier",
        "ratio of optical and clock responses",
        "(pi/2) sin(Omega)/Omega tending to pi/2 at long wavelength, unchanged by common first-order rescaling",
        "assume unequal clock and wave couplings or a different store geometry",
    )
    yield (
        "clockpath",
        "clockmetricfit",
        "conditional single weak static isotropic metric in supplied coordinates with common source calibration",
        "rest phase as proper time, optical response as null index and supplied Cassini interval for gamma",
        "consistency of the two calibrated responses",
        "required gamma pi/2 minus one lies below the supplied interval, excluding this direct identification",
        "infer a mechanical force law or universally exclude other interpretations",
    )
    clock = "207-coordinate scalar-clock graph on the infinite cubic lattice, exact references and one occupied timing"
    yield (
        "sourceclock",
        "sourceclock",
        clock,
        "zero initial scalar and paired signal stock E at most 1/900",
        "four-tick section and local scalar guard",
        "orthogonal wave and storage exchange preserves E, neighbor averaging plus twice local stock keeps scalar between zero and 44E",
        "apply the permanent guard to a periodic box with positive mean stock",
    )
    yield (
        "sourceclock",
        "sourceheat",
        clock,
        "nonzero compact stationary stock E within the guard, zero initial scalar",
        "scalar tail, mass and squared norm",
        "limiting tail 4E/(pi r), mass 2nE and squared norm of order sqrt(n), with positive limiting stock density separately incompatible with perpetual bounded operation",
        "include the scalar in a uniformly bounded total quadratic budget",
    )
    yield (
        "sourceclock",
        "twoticks",
        clock,
        "co-located rest differences of equal radius and a pure initial z circulation on a symmetric unit square within the guard",
        "local signed rotation and two-step return",
        "rest clock rotates clockwise by pi/2 minus twice atan(F), square tends to two distinct alternating phases in the same field",
        "deduce a universal clock rate from the pinned rest mode",
    )
    yield (
        "sourceclock",
        "clocknative",
        "audited 207-coordinate four-tick graph on a periodic five-cube",
        "eight fixed starts for 48 sections with independent pinned-source walk counts",
        "raw errors and image times",
        "peak raw error below 7e-16, 686 scalar comparisons, first origin images at sections 6 single, 4 two-source and 5 square",
        "infer infinite-time raw stability from periodic traces",
    )
    yield (
        "pulsedelay",
        "pulsedelay",
        "fixed finite bounded sources and bounded field in idle bulk, exact free comparison",
        "uniformly smooth moving reference on a fixed rescaled interior patch with nonzero open limit and common read window",
        "joint fit of spatial and temporal shifts after optimizing complex gain",
        "unique global continuous optimum within O(L^(-1/2)) sites and sections for all waits at large L, integer optimum eventually zero",
        "infer global uniqueness from the five planted phase samples alone",
    )
    yield (
        "pulsedelay",
        "delaybias",
        "one quiet +x edge with empty storage below onset, fixed positive scaled wait",
        "edge field a times its column plus moving packet b times L^(3/2) times the projected column divided by 1−iLω across the shared window away from axial nulls, fixed nonzero real a,b",
        "fitted delay against the full free launch in the positive delay convention",
        "delay times sqrt(L) tends to a/b from edge radiation and tends to zero when subtracting the matched edge-only history",
        "interpret the superposition bias as a propagation speed change",
    )
    source = "idle infinite cubic exterior, bounded field and bounded injections on fixed finite columns, change relative to free evolution of the same launch"
    yield (
        "restsignal",
        "restsignal",
        source,
        "arbitrary histories for N sections observed on the positive cluster at radius 1/L",
        "induced band norm",
        "O(L^(-3/2) + sqrt(N)/L²), sharp L^(-3/2) order on bounded macroscopic intervals",
        "bound the entire field including pre-existing low frequencies",
    )
    yield (
        "restsignal",
        "restmoment",
        source,
        "convergent noncycle primitive and Cesaro cycle current with N=floor(tL), fixed t positive",
        "leading interaction-picture vector over the rescaled ball",
        "dipole and circulation area determine the limit, with rank six in the ambient signed vectors",
        "recover the six components from integrated squared intensity alone",
    )
    yield (
        "restsignal",
        "restedge",
        source,
        "settled single quiet edge with field a times its own column and empty port, or a guarded stationary square current J",
        "fixed and moving induced terms at positive scaled time",
        "edge coefficients a²/(72 pi²) and a²/(36 pi²) after L³ scaling, square has zero dipole and signed area J along its normal",
        "attribute outgoing power to an unchanged stationary square from the comparison alone",
    )
    yield (
        "restsignal",
        "longpulse",
        source,
        "fixed smooth rescaled profile supported inside unit ball, arbitrary observation time, translation x and free delay",
        "one positive-cluster packet pairing",
        "uniform O(L^(-3/2) (1+|x|/L)^(-1/2))",
        "narrow the rescaled spectral support without uniform smoothness",
    )
    yield (
        "restsignal",
        "traincost",
        source,
        "prescribed single edge with cumulative sin(n/(4L)), N/L diverging and N=O(L^4)",
        "whole induced low positive band squared norm times L^4/N",
        "limit 1/(768 pi), allowing aggregate order one at order L^4 sections",
        "assume autonomous generation of the prescribed train",
    )
    yield (
        "lateband",
        "quietband",
        source,
        "fixed finite three-dimensional array of quiet swaps and bounded joint launch norm",
        "induced positive cluster norm in the radius 1/L ball",
        "O(L^(-3/2)) uniformly for all times without global decay of internal oscillations",
        "allow the array to grow with L",
    )
    yield (
        "lateband",
        "lateband",
        source,
        "fixed nonlinear array with guarded storage transform and common square-summed departure budget, proved for the isolated square within .0025",
        "induced positive cluster norm in the radius 1/L ball",
        "O(L^(-3/2)) uniformly for all times including sustained stationary turns",
        "assume every nonlinear layout automatically has the departure budget",
    )
    layout = "resolved iid seven-label bulk, same bounded initial signal, fixed smooth packet tests over bounded macroscopic time"
    yield (
        "layoutcost",
        "layoutcount",
        layout,
        "arbitrary static changes to winning labels, counted per changed site",
        "minimum order of the site count for a nonvanishing leading discrepancy",
        "o(L log L) is insufficient almost surely even without connectivity, while a prepared grid suffices at order L log L",
        "move the selected sites independently at each section",
    )
    yield (
        "layoutcost",
        "layoutcost",
        layout,
        "independent uniform contender launches in [.1,1], static adjustments inside the same box with unique resolved winners",
        "sum of squared adjustments across all contenders for a leading discrepancy",
        "sharp order L log L almost surely, with target swaps costing at most 324/25 per prescribed site",
        "infer a bound on transient raw competition or grant free near-tie edits",
    )
    medium = "typical iid seven-label exterior and fixed smooth packet list for at most TL sections with bounded signal"
    yield (
        "materialcone",
        "materialcone",
        medium,
        "arbitrary changed rows inside defects with scaled spacetime tube volume O(r squared), including any collar",
        "transported packet amplitudes between any two sections",
        "all changes vanish in the limit even with bounded-speed moving bodies and swept strings",
        "claim full norm convergence without matching initial signal and norm conservation",
    )
    yield (
        "materialcone",
        "thinbody",
        medium,
        "connected enclosure of o(L log L) sites advancing by bounded Hausdorff steps",
        "change in the leading packet amplitudes",
        "vanishes by the mesoscopic tube bound, also for disconnected defects satisfying that bound",
        "assume only cardinality for arbitrary disconnected defects",
    )
    yield (
        "materialcone",
        "anglefield",
        medium,
        "unchanged active directions and bounded storage factor kappa with vanishing normalized deviation and summed normalized variation",
        "leading transported projections after reweighting stationary port amplitudes",
        "unchanged in the limit even for static rotations on a vanishing volume fraction",
        "change selectors on any vanishing volume fraction",
    )
    yield (
        "materialcone",
        "wiregrid",
        "quiet complete parallel +x lines with finite signal support at each tested section",
        "transverse flux weights ending on the selected lines",
        "weighted upper magnetic sum with field and storage boundary corrections",
        "the corrected sum is invariant and a single idle hole gives a signed defect of minus two per unit incident amplitude",
        "drop an arbitrary selected site while retaining the identity",
    )
    yield (
        "materialcone",
        "gridscale",
        medium,
        "prepared parallel +x grid of pitch floor(L/(K log L)) for fixed K positive and smooth subthreshold B_y launch below the plane of nonzero integral",
        "overlap with the undisturbed packet after normal transit",
        "overlap drops by a nonvanishing amount, with upper magnetic sum separation for sufficiently large K",
        "assert all connected bodies at this size change the leading amplitudes",
    )
    yield (
        "materialcone",
        "sheetmode",
        "homogeneous idle bulk with one complete quiet +x plane",
        "normal incidence from negative z on the open acoustic branch",
        "complex transverse electric reflection and transmission",
        "x reflection tends to minus one at long wavelength while y transmits, with eight modal checks",
        "use the idle modal amplitudes as quantitative iid transmission coefficients",
    )
    yield (
        "aperturebound",
        "cyclecore",
        "quiet stationary space for independent one-arrow selectors",
        "square-integrable fixed current state including its associated field",
        "full mean-square approximation by fixed current states",
        "bounded port values on cycles of bounded length suffice with both cutoffs depending on accuracy",
        "require a common bound on all associated field amplitudes",
    )
    packet = "resolved iid seven-label upstream signal, fixed independent smooth packets and at most TL sections for fixed T"
    yield (
        "aperturebound",
        "pulsevolume",
        packet,
        "unit vectors in the quiet transported span, with bounded local observations",
        "instantaneous collection of a fixed positive fraction",
        "order L cubed sites are necessary and sufficient even for adaptive apertures, almost surely",
        "apply the instantaneous volume cost to a time-integrating detector",
    )
    yield (
        "aperturebound",
        "pulsegap",
        packet,
        "exact signal norm at most .01 with a positive threshold event",
        "squared distance to the refitted packet span at every section",
        "at least 347/3171942400 per simultaneous firing up to vanishing error using the maximum count, sharp infimum for one onset",
        "sum the threshold cost over distinct firing times",
    )
    yield (
        "aperturebound",
        "pulseisolation",
        packet,
        "freeze unitary turns differing from quiet at uniformly o(L) sites per section",
        "norm discrepancy on transported unit test vectors between any two sections",
        "vanishes uniformly in either direction even with changing firing sets",
        "recompute a different nonlinear history after changing the test input",
    )
    yield (
        "aperturebound",
        "pulseconvert",
        packet,
        "bounded actual nonlinear history within the resolved signal guard",
        "projection onto the quiet moving basis and squared residual",
        "both vary by o(1), so signals concentrated on o(L cubed) sites cannot enter these modes at order one or conversely",
        "extend the conversion obstruction to unspecified radiation or growing packet families",
    )
    yield (
        "roughzero",
        "quietjets",
        "complete quiet section history in a fixed layout with nonzero common limiting velocity at both ends",
        "amplitudes bounded by a polynomial in time times exp(−a r/log(e+r)) about the center with a positive",
        "alternating temporal derivatives and entire signal",
        "all derivatives vanish at every site and quasianalytic uniqueness forces zero signal",
        "conclude uniqueness from finitely many alternating moments",
    )
    yield (
        "roughzero",
        "edgespeed",
        "resolved infinite fixed layout with arbitrary realized turns and finite launch norm",
        "fixed history with at most summable additive section errors and a fixed aperture",
        "nonvanishing signal concentration along any signed axis",
        "upper speed sqrt(5)/4 per section, with no asserted attainment",
        "extend this concentration ceiling to arbitrarily small first influences",
    )
    yield (
        "roughzero",
        "leadplane",
        "first escape across a bounding plane into a blank half-space under exact resolved turns",
        "whole incoming plane including all transverse slots with no prior stored signal beyond",
        "next outermost incoming norm relative to a nonzero preceding front",
        "between (sqrt(41)−3)/32 and (sqrt(41)+3)/32 at each unit advance",
        "require survival at one fixed transverse coordinate",
    )
    yield (
        "roughzero",
        "steeptail",
        "fixed resolved layout and exact section dynamics with constant nonzero finite signal norm",
        "both centered axial exponential norms grow at most subexponentially, m=(sqrt(41)−3)/32, C=(1+sqrt(1−m²))/m, alpha above log(C)/(1−sqrt(5)/4)",
        "upper limiting absolute axial displacement per section",
        "at most log(C)/alpha, hence sublinear if all exponents qualify",
        "require localization only of the initial launch",
    )
    yield (
        "roughzero",
        "roughzero",
        "infinite resolved cubic sections on any fixed arrow layout, quiet exchange and bounded stack norm",
        "bounded center increments, fixed local visibility in all but sublinear many fixed-length windows, empirical offset power bounded by C exp(−a r/log(e+r)) with a positive",
        "endpoint displacement on growing intervals",
        "sublinear even with local errors vanishing in recentered empirical probability",
        "allow a persistent polynomial halo with no stronger bound",
    )
    yield (
        "roughzero",
        "returnangle",
        "fixed layouts with resolved threshold turns, bounded stack norm and bounded center increments",
        "linear progress and fixed local visibility except sublinear misses, empirical offset power bounded by C exp(−a r/log(e+r)) with a positive",
        "minors of current and consecutive stored sum at one site and timing",
        "positive density above a positive threshold within bounded radius and lag, forcing positive mean squared error of every static ratio fit",
        "use two different sites or timing residues as evidence for repeated same-port changes",
    )
    yield (
        "roughzero",
        "turn_anchor",
        "one fixed selected port, other labels idle, free inverse point insertion of amplitude 1/2000 and blank storage",
        "first two visits at the same port",
        "signed current and stored-sum determinant",
        "strictly negative despite finite-source obstruction to travel",
        "deduce translation from a nonzero determinant",
    )
    yield (
        "farcone",
        "flight_information",
        "iid positive idle probability or fully occupied iid arrows with quiet exchange in matching parallel boxes",
        "bounded upstream norm, eligible bounded-speed linear displacement, bounded start and fixed observation tolerance, exact or controlled late comparison",
        "mutual information in n rounded positions about the selector layout for joint rare-event probability alpha",
        "at least alpha times c n minus log 2 in nats with c equal to matching box probability times v divided by 192D",
        "deduce linear information for a route whose success probability can vanish",
    )
    yield (
        "farcone",
        "flight_bends",
        "same iid box comparison with idle probability positive or quiet homogeneous arrow boxes at full occupancy",
        "almost every frozen layout, controlled late errors and bounded upstream norm, bounded speed and start, linear displacement with fixed-aperture bounded-gap visibility",
        "mean norm of position second differences",
        "strictly positive lower bound eventually by fixed-length chord approximation",
        "exclude a limiting average velocity with arbitrary unbounded excursions",
    )
    yield (
        "farcone",
        "far_projection",
        "infinite finite-range homogeneous unitary with analytic phases and almost every regular nonconstant level free of planar patches",
        "fixed launch and finitely many fixed source columns, bounded field norm under arbitrary feedback",
        "power in a fixed aperture translated to infinity",
        "vanishes uniformly over observation times and feedback with the common bound",
        "move the launch with the target without compactness",
    )
    yield (
        "farcone",
        "far_trace",
        "free infinite cubic wedge Z with r fixed generators and their signed time translates",
        "cube of L sites per side, same generator list for every target",
        "sum of local projection traces",
        "at most (80L+2)r, linear order attained for a moving point generator",
        "interpret cube average as a pointwise inverse square law",
    )
    yield (
        "farcone",
        "far_line",
        "negative-line free W with one x-rail point source",
        "all signed time translates and x-rail test translated by d",
        "squared norm of projection",
        "3/5 + (2/5) times 9 to the power minus absolute d",
        "deduce persistent localization of a single freely evolving pulse",
    )
    yield (
        "farcone",
        "far_four",
        "infinite free Z with nonzero finite total power",
        "one site each at x=0,2,4,6 with y=z=0 in sections 0,4,8,12",
        "least observed fraction and supremum of average fraction",
        "least below .288889 and supremum of average bracketed by .288888 and .288889",
        "claim a matching lower bound on the optimal minimum",
    )
    for suffix, pattern, invalid in (
        (
            "idle",
            "iid frozen selectors with positive idle probability and homogeneous idle boxes, active turns allowed outside",
            "assume a changing selector layout inherits iid frozen boxes",
        ),
        (
            "parallel",
            "fully occupied iid arrows with one positive-probability direction and quiet exchange in its homogeneous boxes",
            "allow arbitrary nonlinear turns throughout the fully occupied boxes",
        ),
    ):
        yield (
            "farcone",
            "flight_" + suffix,
            pattern,
            "bounded upstream norm, exact or uniformly vanishing late local errors on the traveled cone, fixed detection radius and threshold, bounded start and fixed speed bound",
            "linear displacement with fixed tracking tolerance and detections at bounded gaps",
            "almost surely requires at least linearly many affine pieces, otherwise a positive fraction of detection windows fail",
            invalid,
        )
    yield (
        "slideprice",
        "slide_exit",
        "continuous launch paths on one lattice with continuous translation-equivariant position",
        "bounded recentered observations precompact with all late limits in a closed resting family and endpoint separation diverging",
        "limiting positions of connected resting histories",
        "one connected subset has unbounded positions by nested first exits",
        "infer motion merely from a connected family covering all positions",
    )
    yield (
        "slideprice",
        "slide_degree",
        "continuous unit-ball launches and anchored compactness with a continuous preclip marker",
        "invertible affine boundary response with uniform error below minimum stretching by a diverging margin, strict near and far opposite marker signs",
        "limiting coverage and marginal marker updates",
        "every bounded target is reached in the limit and a threshold tie occurs on each radial direction",
        "replace uniform boundary control by pointwise limiting velocities",
    )
    yield (
        "slideprice",
        "slide_minimum",
        "negative 23-register line under four 1.1 caps and continuous persistent launch paths with total approaching the minimum",
        "uniformly diverging time since first mark, middle-half center, endpoint separation diverges",
        "necessary minimum histories and field heights",
        "connected positions covering all fractional phases and at least one exact preclip threshold tie",
        "assume arbitrary near-minimum interpolations persist",
    )
    yield (
        "slideprice",
        "coast_real",
        "relaxed D1 real ring of length 160 or infinite line, five adjacent A seeds exactly 4/5, rest zero",
        "600 warm ticks then one raw forcing on A at offsets ±2 and ±3 of absolute size at most 1e−15 per site",
        "late state and its dominant active multiplier",
        "same fixed profile as unforced with isolated multiplier between .999988 and .999989",
        "apply the tiny-input enclosure to the archived .1 through .8 kicks",
    )
    yield (
        "slideprice",
        "coast_float",
        "archived relaxed D1 periodic binary64 grid, six four-site kicks and control",
        "warm 600 and extend to an exact floating repeat or four million ticks, compare both tracker cutoffs",
        "integer offsets for control then .1,.2,.3,.45,.6,.8 and full translated profile error",
        "0,0,1,1,1,1,2 within 8e−12 in state sup norm with bit periods one or two",
        "infer real-arithmetic asymptotes for large kicks from bit recurrence",
    )
    yield (
        "slideprice",
        "coast_mode",
        "relaxed real D1 limiting fixed profile and its active Jacobian",
        "right derivative of four-site forcing positive on +2,+3 and negative on −2,−3 including absolute load",
        "contribution of isolated mode to linear activator center response",
        "positive coefficient and more than half of modal amplitude retained after 57000 ticks",
        "infer a lower bound on the entire finite-warm displacement",
    )
    yield (
        "finitekick",
        "kick_compact_operator",
        "stationary unitary leading scattering with compact deviation from identity on almost every tested frequency shell",
        "bounded self-adjoint reading without shell eigenvectors, conserved on arbitrary small inputs with no other leading contribution",
        "scattering on tested frequencies",
        "identity almost everywhere by compact positive eigenspace invariance",
        "replace shellwise absence of eigenvectors by global absence of atoms",
    )
    yield (
        "finitekick",
        "kick_fiber",
        "one angular shell with nonzero finite-rank deviation from identity of a unitary scatterer",
        "three bounded scalar multipliers with every nonzero real linear combination free of eigenvectors",
        "rank of outgoing minus incoming quadratic moments at one common input under additions unchanged by scattering",
        "three even at fixed norm with an additional orthogonal direction",
        "infer invisibility to every internal recorder from the free asymptotes",
    )
    yield (
        "finitekick",
        "kick_work",
        "conditional rest-frame kinetic test with leading acquired momentum epsilon squared times q and open q range",
        "independently calibrated momentum and energy, positive definite rest Hessian A, fourth-order energy balance with no other work or storage",
        "fourth-order radiation deficit coefficient and independent measurements to identify A",
        "half q transpose A q, six independent quadratic evaluations",
        "infer fourth-order work from unitary leading radiation alone",
    )
    yield (
        "compactkick",
        "kick_remote",
        "one resolved xy square, quiet or one isolated write, finite signed preparations outside any fixed radius",
        "common compact base with empty ports and compact additions invisible at every selected scalar contact, common added norm",
        "outgoing minus launch first velocity moments with identical scalar histories and matched incoming and outgoing norms across trials",
        "an open three-dimensional set with equal temporal power spectra for opposite additions",
        "require identical frequency powers across the entire compact family",
    )
    yield (
        "quietkick",
        "kick_history",
        "one resolved xy square, quiet scattering or an isolated turn sufficiently close above onset",
        "real moving additions invisible to all four scalar ports at all sections, equal added norm shell by shell",
        "outgoing minus incoming first velocity moment with fixed incident and stored histories and both temporal power spectra",
        "an open three-dimensional set, requiring rank at least three in any differentiable endpoint correction",
        "assume equality of all local field coordinates",
    )
    yield (
        "quietkick",
        "kick_radius",
        "same scattering comparisons with additional translated insertion readings",
        "added wave invisible for every integer time and all taxicab displacements through radius two",
        "change in the three signed velocity moment differences",
        "zero by the spatial numerator stencil and bounded spectral cutoff limit",
        "claim two is the smallest possible radius or infer a finite read time",
    )
    yield (
        "turnmoment",
        "turn_even",
        "both resolved square orientations and idle exterior, quiet and isolated arrivals including reversed signs",
        "common translated fixed-radius conserved sum continuous on trials and C² near resolved blanks, idle commutation and same weak formation or idle shell test",
        "even excess on admitted moving idle waves and small written records",
        "zero including finite wavelengths by the common moving multiplier and idle DC obstruction",
        "infer above-threshold balance from weak startup alone",
    )
    yield (
        "turnmoment",
        "turn_polar",
        "two-layout isolated write tests with additive asymptotic balance",
        "common bounded translation and free-step invariant quadratic radiation reading per component, polar under spatial inversion and record-only correction",
        "vector price on moving radiation and small records",
        "zero independently of the formation test and without positivity",
        "an extra persistent body carrying a history-dependent correction",
    )
    yield (
        "turnmoment",
        "turn_axis",
        "free moving unshifted branch with time factor exp(−iω)",
        "momentum (π/2,0,0) and its reflected counterpart",
        "x group velocities at equal norm",
        "opposite signs with squared magnitude 1/7",
        "equate the signed velocity moment with physical momentum by assumption",
    )
    turns = "resolved single-square quiet and isolated single-turn scattering on the infinite lattice, one populated residue and absolutely continuous input"
    yield (
        "turnweight",
        "turn_radiation",
        turns,
        "both xy and yz layouts, common bounded translation and free-step invariant quadratic radiation balance plus fixed-state term alone",
        "price on free moving fields",
        "one real multiple of squared norm across all twelve moving dimensions per generic momentum",
        "only xy ports for the entire shifted branch",
    )
    yield (
        "turnweight",
        "turn_record",
        turns,
        "same balance over the open isolated-event families with both signs, zero blank price",
        "price on the resulting small fixed records",
        "same multiple of their squared norm on an interval about zero",
        "all large stationary currents included",
    )
    yield (
        "turnweight",
        "turn_tangent",
        turns,
        "focused event inside the isolation interval and small opposite variations along V²X−V⁻¹X",
        "temporal first-difference cost change at equal incident norms and identical records",
        "nonzero variation even allowing an arbitrary record-only correction",
        "certified isolation at the nominal numerical excess of 1e−5",
    )
    pulse = "infinite resolved iid seven-role section, normalized divergence-free smooth magnetic envelope inside unit ball, quiet scaling, radius 2L at launch and floor(tL) sections with fixed vt>3"
    yield (
        "bulkflux",
        "flux_ball",
        pulse,
        "count joint squared contrast including stored ports, divided by squared launch multiplier",
        "almost sure limit of net drop inside the ball",
        "1/(1+β), above .85898",
        "sharp finite-L front assumed",
    )
    yield (
        "bulkflux",
        "flux_collar",
        pulse,
        "bulkprice weak formation and blank minimum, translated fixed-stencil C² density, opposite signs minus twice blank",
        "signed quadratic content and even excess at both sharp endpoints",
        "o(1), hence vanishing integrated signed outward excess given local continuity",
        "O(1/L) rate asserted for the sharp surface from packet convergence alone",
    )
    yield (
        "bulkflux",
        "flux_current",
        "same bulkprice comparison and resolved medium, smooth stationary packets in the nine directions",
        "bounded local section flux Hessians satisfying the local continuity identity, bounded Lipschitz macroscopic test",
        "weighted net directional quadratic current uniformly in section time",
        "O(1/L) even with finite-range divergence-free additions",
        "sum of absolute counterflows",
    )
    yield (
        "bulkflux",
        "flux_even",
        "same bulkprice resolved packets, quiet section dynamics and local continuity",
        "smooth local flux, even excess against bounded Lipschitz tests on fixed bounded macroscopic intervals",
        "weighted nonlinear even current",
        "o(1) uniformly on those intervals by time nets and Taylor bounds",
        "unnormalized accumulation over all intervening ticks inferred from pointwise smallness",
    )
    yield (
        "bulkflux",
        "flux_shift",
        "independent signed one-dimensional two-shift control",
        "triangular right pulse at launch with normalized difference cost and specified local divergence",
        "L times normalized current against x/L",
        "equals −1 minus half the difference cost",
        "infer saturation of this rate on the cubic graph",
    )
    bulk = "878 or 881 weak formation comparison with bank-two field and scalar variations, common translated fixed-radius C² density near resolved blanks, joint bank-zero Hessian PSD for all large periodic layouts"
    yield (
        "bulkprice",
        "bulk_columns",
        bulk,
        "conservation on supported starts or infinite finite-resampling differences as in birthprice",
        "joint field and port Hessian kernel on large periodic side N",
        "at least 2N³−1−indicator of even N independent compact-pattern columns without idle collars",
        "only field block PSD with unconstrained mixed port terms",
    )
    yield (
        "bulkprice",
        "bulk_nine",
        bulk,
        "same formation conservation with iid resolved arrows at occupation 6/7, positive area metric and all twist directions",
        "dimension generated in the stationary kernel from three uniform magnetic columns",
        "nine including three corrected electric and three adjoint area directions",
        "only one twist axis generating seven",
    )
    yield (
        "bulkprice",
        "bulk_packet",
        bulk,
        "same conservation and iid layout, smooth compact normalized width L envelopes on the nine stationary amplitudes",
        "quadratic form on independently prepared resolved packets",
        "O(L^-2) almost surely and in mean",
        "all stationary spectators classified by the nine directions",
    )
    yield (
        "bulkprice",
        "bulk_excess",
        bulk,
        "same packet test with an actual local minimum at blank on the joint signal slice",
        "full nonlinear excess at packet preparation",
        "tends to zero almost surely without a specified rate",
        "infer quadratic decay rate for the full Taylor remainder from C² alone",
    )
    weak = "translated fixed-radius continuous density, weak independent startup intervals on 878 or 881 with blank receivers"
    yield (
        "birthprice",
        "birth_finite",
        weak,
        "conserved every tick almost surely on arbitrarily large periodic boxes, C² near limiting idle blank",
        "ideal idle field Hessian after transfer from startup",
        "signed cube nullity and zero electric and magnetic DC columns without restarting, quadratic compression bound at a minimum",
        "only a fixed pair of launch signals",
    )
    yield (
        "birthprice",
        "birth_infinite",
        weak,
        "infinite lattice, C² near finite zero-signal histories, conservation of differences for almost every finite field resampling pair at common background for all sufficiently small common scales per pair",
        "periodic Hessian identity via fixed-horizon coefficient comparison",
        "same signed idle obstruction without a uniform scale or postselection restart",
        "only an invariant expected density",
    )
    yield (
        "birthprice",
        "birth_panel",
        "881 side-five periodic startup at bank two with .001 inward cube",
        "six native launches, balanced idle duplicate edits of 0 or ±.01 on the cube, two auxiliary settings",
        "competitor gaps after one tick and cube amplitude contrast",
        "sampled gaps vanish, positive edit lowers amplitude and negative raises it at ticks 8 and 18",
        "infer a distant-shell measurement from this local edit",
    )
    yield (
        "coldprice",
        "cold_variance",
        DRAW,
        "nominal opposite arms at fixed ε, sufficient origin and growing-cone guards, almost every compatible layout, condition on all offsite data and remote scores at one fixed site outside the arms",
        "conditional variance of limiting signal value given also the future competitor history",
        "positive on a set of positive conditional probability at any fixed remote displacement",
        "positive variance for every offsite draw and remote score",
    )
    yield (
        "coldprice",
        "cold_aperture",
        DRAW,
        "nominal opposite arms at fixed ε on the sufficient event with matched blank, even given all winner labels and scores",
        "exact recovery of limiting signal value from a fixed finite launch window",
        "no rule succeeds almost surely, including sums of local excesses with fixed radius",
        "recover by late observation or increasing apertures",
    )
    patch = "translated radius-r density on a resolved iid seven-way blank, ten-tick conservation on small finite bank-zero restarts of field and port means and contrasts"
    yield (
        "idlepatch",
        "patch_transfer",
        patch,
        "other stages and receiver blank, simultaneous open variation on each fixed finite support",
        "idle patch sufficient to transfer the section identity to large idle tori",
        "side 4(r+1)+1 from one spatial shift",
        "only the original random competition launch law",
    )
    yield (
        "idlepatch",
        "patch_nullity",
        patch,
        "continuity on visited closure and field Hessian at blank including idle slices",
        "almost sure lower limit of independent compact field null directions per cell",
        "at least 2·7^(-(4r+2)^3) counting overlapping complete collars",
        "exact density of all zero modes inferred from collar counts",
    )
    yield (
        "idlepatch",
        "patch_electric",
        patch,
        "same regularity with blank minimum and arbitrarily large idle patches",
        "Hessian form on unit pure electric smooth packets of width L orthogonal to both compact families",
        "O(L^-2) on the patch sequence, excluding a uniform positive quadratic floor",
        "typical bulk pricing inferred from rare patches",
    )
    yield (
        "cubeprice",
        "cube_flat",
        "resolved idle controls on sufficiently large periodic cubes",
        "fixed-stencil sum conserved through distant mean changes, continuous on visited closure and locally Hölder above 1/2 on ideal slice",
        "value on small bank-zero inward cube signals, independent even and odd coefficients",
        "equals blank independently of late calibration",
        "conservation only on ideal controls without the separated shell",
    )
    yield (
        "waveprice",
        "cube_rank",
        "same idle shell comparisons with continuity on visited closure, side N large relative to stencil",
        "fixed-radius sum, twice differentiable at field zero on ideal bank-zero slice, signed allowed",
        "field Hessian at blank",
        "nullity at least 2N³−1−indicator of even N without translation symmetry",
        "Hessian of a conserved quantity on a constrained wave sector alone",
    )
    yield (
        "waveprice",
        "cube_dc",
        "same continuous idle shell comparisons on all large volumes",
        "common translated fixed-radius density, twice differentiable total at ideal field zero on the slice",
        "zero-momentum field Hessian",
        "kills all electric and magnetic columns even for signed prices",
        "spatially varying density without translation averaging",
    )
    yield (
        "waveprice",
        "cube_compression",
        "same translated shell comparisons and ideal-slice Hessian",
        "blank is a local minimum and the field symbol is positive semidefinite near zero",
        "electric and magnetic compression of the Hessian",
        "O(|k|²) at zero momentum",
        "arbitrary cross terms into the other modes",
    )
    yield (
        "assemblyflow",
        "assembly_overlap",
        DRAW,
        "cold bank-two xy arms on the late cone guard with ideal references, all other residues empty",
        "limiting signal norm relative to launch amplitude for either decision",
        "between .21 and 1.04 using the hidden xz overlap, including hidden signal power",
        "pricing only the observable output",
    )
    yield (
        "assemblyflow",
        "assembly_common",
        DRAW,
        "same bank-two geometry in a shared medium with independent competitor draws, tune each sign case separately within [.008,.009]",
        "probability that both permanent decisions can realize every conserved value in [.0084²,.0085²]",
        "above .092 under the supplied law and fixed auxiliary preparation",
        "require identical bare amplitude without tuning",
    )
    yield (
        "priceextent",
        "price_extent",
        "resolved idle lattice or periodic sides greater than 4n+4",
        "late-calibrated signal total, independent positive mean shift ≤1e−5 and nonzero contrast ≤.001 at separation 2n on the specified rails",
        "joint total minus both singles plus blank",
        "strictly negative at every n≥1, excluding additive densities of uniform finite radius",
        "calibration specified on one fixed volume without any uniform radius requirement",
    )
    yield (
        "pricedflow",
        "priced_limit",
        "878 or 881 exact section graph near resolved controls, periodic or square summable signals",
        "positive carrier branches with guarded initial paths and common slack below .01 on each first bank-zero arrival",
        "limiting rolling ten-frame signal power",
        "continuous conserved total with nonnegative allocations and exponentially small truncation errors, independent of the receiver",
        "arbitrary unresolved competitors without transient estimates",
    )
    yield (
        "pricedflow",
        "priced_panel",
        "881 binary64 periodic receiver with matched startup offsets and seed 99819",
        "four .009 launches through tick 80, coin before shift and endpoint 79",
        "finite proportional allocation and rolling power",
        "local balance error below 1.1e−20 despite startup drift, both opposite signs miss the 1e−12 endpoint sensitivity scout",
        "reversed displacement used as the transfer",
    )
    raw = "finite autonomous exact real unit-rate integer ARCHĒ, every coordinate overwritten"
    yield (
        "rawprice",
        "raw_polynomial",
        raw,
        "fixed real polynomial conserved on positive raw volume at a positive integer return, possibly chosen per start",
        "full polynomial in raw coordinates",
        "must be constant",
        "paired normalized signals at prescribed controls only",
    )
    yield (
        "rawprice",
        "raw_menu",
        raw,
        "fixed finite monic menu with raw polynomial coefficients on fixed finite windows, same value recurring arbitrarily late",
        "possible recurrent readings outside a null set",
        "finite list of constants, hence one value for a continuous reading on a connected open set with almost sure recurrence",
        "unbounded observation memory",
    )
    yield (
        "rawprice",
        "raw_density",
        "translated finite-range exact integer update as in the full raw polynomial test",
        "continuous translated local monic-window density with finite-stencil continuity identity on unrestricted inputs",
        "density as a function of the initial stencil",
        "constant plus finite spatial divergence by periodic summation and anchored subset decomposition",
        "expectation conserved under one stationary law",
    )
    yield (
        "rawprice",
        "raw_simplex",
        raw,
        "full rational simplex through degree d, grid denominators prime to 11, nonzero mesh, common branch word",
        "rank on nonconstant monomials of input minus output",
        "full even with modular collisions, including degree 12 rank 12 at lag three",
        "arbitrary mixed branches on a grid colliding modulo 11",
    )
    yield (
        "rawprice",
        "raw_final_labels",
        raw,
        "full rational simplex of degree ≤10, denominators and mesh units at 11, common final shrink labels",
        "rank on nonconstant monomials of input minus output",
        "full with no earlier branch agreement needed",
        "final shrink labels alone at unrestricted degree",
    )
    yield (
        "rawprice",
        "raw_triangle",
        "exact autonomous signed self-positive triangle with reciprocal negative contacts",
        "quadratic simplex from (.3,−.1,−.1), mesh 1/32, largest absolute nonconstant coefficient one",
        "maximum absolute balance error across ten points",
        "above .0000069 at each lag 1, 2, 7 and 10",
        "arbitrary rescaling without coefficient normalization",
    )
    yield (
        "rawprice",
        "raw_ratio",
        "two independent positive weight-eight unary self rows",
        "both coordinates in (.5,1) with Q(x)Q(y) nonzero for the fixed point polynomial Q",
        "rational ratio (x−y)²/(Q(x)Q(y))",
        "nonconstant and invariant, three separate exact values through 16 steps",
        "continuous extension to the common attracting fixed point",
    )
    yield (
        "drivenprice",
        "driven_segment",
        "one-way 881 triangle, x≥0 and y=z=−u≤0, nonnegative drives above .1τ spaced at least seven ticks apart",
        "conservation for the whole segment from blank with common upstream future, continuous initial price and uniform receiver modulus along that path",
        "total variation between receiver choices at the same upstream state",
        "zero even for signed compensating prices",
        "continuity on two isolated stationary states only",
    )
    yield (
        "drivenprice",
        "driven_spread",
        "same cone, common nonnegative H≤.1τ outside one residue modulo ten",
        "all segment histories through tick 4096, absolute step error ≤δ and uniform receiver maximum-norm Lipschitz constant L",
        "initial price oscillation across the segment",
        "at most 8800δ + 1e−12 L",
        "receiver writes back into the upstream evolution",
    )
    yield (
        "recordcost",
        "record_cost",
        "one-way receiver starting empty, each encountered drive admits a compensating preimage of blank",
        "common exact balance on actual and compensating inputs, finite relative costs, nonnegative compensating prices",
        "final excess relative to blank at the same upstream state",
        "equals the negative sum of compensating prices and cannot be positive",
        "balance tested only along the actual history",
    )
    yield (
        "recordcost",
        "record_error",
        DRAW,
        "successful bright start with receiver excess at 59 at least λx² for λ>0, all compensating prices nonnegative",
        "largest absolute one-step balance error over actual and alternative inputs",
        "strictly above .000122λ, allowing interactions with all other coordinates",
        "conserved upstream signal norm assigning the receiver zero excess",
    )
    yield (
        "coldcontact",
        "contest_joint",
        DRAW,
        "shared medium across sign alternatives, specified origin, infinite lattice or tested torus",
        "joint probability of permanent bright x>.12 from tick 59 and all-time dark silence",
        "above .123 by leader count less widening-cone near-tie allowance",
        "packet already in bank zero",
    )
    yield (
        "coldcontact",
        "contest_threshold",
        DRAW,
        "origin +x contender amplitude ≥.82 at tick ten",
        "equal signs at first arrival",
        "x at tick 14 above 6τ implies permanent x>.12 by tick 59 despite later nonnegative drives",
        "eventual origin winner without an arrival-time amplitude bound",
    )
    yield (
        "coldcontact",
        "contest_draws",
        "matched 881 native torus histories through 60 at .009",
        "eight shared draws 99810 through 99817, bank two after inspecting bank zero, conditioned 99818 excluded",
        "origin x>.12 at 60, opposite and blank controls",
        "zero immediate and three delayed bright successes, all opposite and blank silent, immediate 99813 fired without ignition at six",
        "treating conditioned 99818 as a ninth iid draw",
    )
    yield (
        "coldtriad",
        "cold_layout",
        COLD,
        "two neighboring direction differences wedged with the rest difference, arbitrary other resolved selectors",
        "opposite signs under the free step",
        "two-step hidden return with zero incident projections for every selector, bright load ε/√32 at origin",
        "vertical single-rail arms under arbitrary nonplanar selectors",
    )
    yield (
        "coldtriad",
        "cold_deadline",
        COLD,
        "direction differences on any resolved layout or vertical arms on planar tangential layouts, signal error ≤.0003 or ≤.00003 for either",
        "origin x from ticks 51 or 45 respectively",
        "bright permanently above .12 and opposite silent for the appropriate layout, without late isolation",
        "independent continuing noise at every tick",
    )
    yield (
        "coldtriad",
        "cold_noself",
        "triangle with mutual negative unit taps only, from rest",
        "single parity positive inputs ≤.001, x at tick six above 10τ",
        "sign-alternated total and diameter from tick 49",
        "total above .4 and diameter at most .0022, collective oscillation without large signed difference",
        "positive inputs on both tick parities",
    )
    yield (
        "coldtriad",
        "cold_replay",
        "same 881 graph on 5×5×7, binary64 uninterrupted",
        "17 square trials through 80 and nine isolated origin trials through 46",
        "early gate versus later raw difference",
        "eight square single arms fire then return to zero through 80, both bright panels exceed .2 by 42",
        "permanent silence inferred for single arms",
    )
    yield (
        "pulsewait",
        "pulse_wait",
        TRIAD,
        "first x pulse at tick 15 above 1.7e−7, all inputs from 15 onward in [0,.001]",
        "raw x minus y from tick 5300016 onward",
        "permanently above .16, no claim of convergence to a fixed state",
        "same guarantee with arbitrary signed later inputs",
    )
    yield (
        "pulsewait",
        "pulse_native",
        "881-species 5×5×7 calibrated square and origin triangle at ±(.4,.4,0)",
        "reflected (Z−Z*) arms at .008 and .009, triangle sign fixed to upper sign",
        "uninterrupted through tick 17 with independent scalar comparison",
        "four bright fires only at tick 15 and four silent, triangle error below 6e−17",
        "triangle initially blank",
    )
    yield (
        "readytriad",
        "triad_latch",
        TRIAD,
        "one positive x input H≤1e−6 at any tick ≥15, otherwise undriven exact rows",
        "late signed x−y after first smaller-cell clip and one further step",
        "opposite pair remains above .27 in magnitude, x−y clears .14 by more than .13 for either initial sign, blank stays balanced",
        "continuous independent differential noise throughout waiting",
    )
    yield (
        "readytriad",
        "triad_growth",
        TRIAD,
        "one positive x input H≤1e−6 at or after 15, then 42 further quiet steps",
        "factor per tick for x−y while all three signs remain active in the inner box",
        "between 1.00000464 and 1.00000468 until first clip, logarithmic time in inverse H",
        "growth factor imposed immediately on contact",
    )
    yield (
        "readytriad",
        "triad_path",
        TRIAD,
        "after latching, initially empty reciprocal half-line receiving +x and −y without feedback",
        "first five downstream sites and later recruitment",
        "first five above .1 within twelve updates from latch and unbounded maintained region",
        "path with a feedback edge changing the triangle",
    )
    yield (
        "readytriad",
        "triad_interface",
        "canonical signed triangle with eight attached path sites and a placeholder",
        "48 interface trials with supplied tick-15 input and directed 224-bit bounds",
        "tick-16 positive response versus binary64 at tick 64",
        "all 36 positive pulses exceed .425H, all twelve 1e−25 differences unresolved in binary64",
        "full autonomous two-square composition through the eventual clip",
    )
    yield (
        "passiveport",
        "passive_cov",
        PASSIVE,
        "one growing record per cone, ports initially empty, future on left, fixed lags",
        "sample-centered lag matrices normalized by diagonal of lag zero minus lag one",
        "recover B and K_m in probability up to polarity with stochastic error of order N^−1/2",
        "single fixed finite-power wave observed forever",
    )
    yield (
        "passiveport",
        "passive_period",
        PASSIVE,
        "independent bounded continuous field draws in all ten banks, no central hole, empty auxiliary contrasts",
        "native bank-zero storage history on a cycle with nondegenerate stationary coefficient",
        "consistent denominator ten via rational frequency scan without absolute phase origin",
        "identical stationary words in all ten residues",
    )
    yield (
        "passiveport",
        "passive_short",
        "finite reduced Gaussian covariance at the two corresponding origin vertices",
        "64 sections from empty ports in unit variance before common scaling",
        "centered lag zero cross covariance",
        "standard deviation above .17 and seeded sample above .07 versus limiting value near .00123",
        "successful finite empirical kernel fit",
    )
    yield (
        "passiveport",
        "passive_forecast",
        FORECAST,
        "same magnitude .006 to .007, signed kernels through lag six accurate within .0005 per entry, known local rotation and input units",
        "first C trigger through tick 55 including earlier B turns",
        "opposite signs fire on C corners 0 and 2 at 55 only, equal signs miss throughout",
        "unknown additional incident field",
    )
    yield (
        "passiveport",
        "passive_patch",
        FORECAST,
        "12 open section trials at .006,.0065,.007 and 5-cube native restart at tick 50 on the guarded patch",
        "eight corner responses during the last ten ticks",
        "native maximum error below 1.4e−16, six C hits and six C misses",
        "uninterrupted periodic native run from initial launch",
    )
    yield (
        "loopratio",
        "ratio_geometry",
        RATIO,
        "fixed nonzero local gains and offsets, z distances ≥1 or x distances ≥2, either orientation, ≤1% relative error per change",
        "square root of (C₁/B₁)(B₂/C₂) from B then C",
        "z separation two and equal circulation uniquely isolated in [0.013170192,0.013751219]",
        "one percent of standing levels instead of changes",
    )
    yield (
        "loopratio",
        "ratio_rank",
        RATIO,
        "regular log magnitudes of deposits, coupling, relative gain and b, fixed gains",
        "four changes and optional calibrated deposit",
        "rank four then five, third B-only change predicts C₃=(C₁/B₁)B₃, simultaneous coupling and gain sign ambiguity",
        "independent gains changing between episodes",
    )
    yield (
        "loopratio",
        "ratio_deposit",
        RATIO,
        "common calibrated zero and gain on exchange j, stored p and incidence a",
        "turn increment entering the stationary projection",
        "j+2a+p′−p, equivalently (p²−p′²)/j+p′−p for j≠0, quiet shorthand gives two instead of zero",
        "omit incidence and divide by zero exchange",
    )
    yield (
        "contactline",
        "line_interface",
        "65-site reciprocal line with placeholder contact and outward 290-bit interval replay",
        "receipt center seed scaled by τ, 1e−30 at tick 105 or 106",
        "three aligned sites reaching .1 or total extinction",
        "105 gives triple by 386, 106 clears by 424, adjacent double seed restores 106 triple by 387",
        "composed run of both squares and the line",
    )
    yield (
        "contactline",
        "line_width",
        LINE,
        "single center seed below critical, one sufficiently small positive pulse H at odd t≥3",
        "width of initial raw amplitudes clearing without contact and recruiting with it",
        "Θ(H μ^−t) uniformly with 1.27028<μ<1.27034",
        "same single seed and arbitrary even contact time",
    )
    yield (
        "contactline",
        "line_cost",
        LINE,
        "one-way tap from a separate tester corner of the prepared order pair, common tuned seed for fixed late contact",
        "number of simultaneously recruited sites above .1",
        "unbounded, excluding finite nonincreasing total cost with uniform positive price per such site and finite pulse allowance",
        "unextended calibrated 878 layout without added reciprocal neighbors",
    )
    yield (
        "readcapacity",
        "capacity_upper",
        TURN_BALL,
        "two calibrated histories with identical fixed and alternating spectator output at one fixed remote electric column",
        "distinct section times with absolute signed contrast difference at least γ>0",
        "at most C_M²(N₁+N₂)²/γ² samples even with repeated turns",
        "different stationary spectator signals at the receiver",
    )
    yield (
        "readcapacity",
        "capacity_lower",
        DETECTOR,
        "any fixed finite n, n disjoint preloaded same-residue annuli at strength 1e−11/√n, sufficiently separated arrivals",
        "one common threshold on the signed minus-z projection at height three",
        "n readings of the same bit at margin above 6.25e−31/√n with total probe stock at most 4.624e−19",
        "n independent bits at fixed resolution and prescribed spacing",
    )
    yield (
        "orderrecord",
        "order_listen",
        ORDER_PAIR,
        "B strength 1−δ before or after common C listener 1−x/2, x=ℓd, no tester",
        "C turns and settled port biases in the separated limit",
        "only B first turns C, leaving −x+y versus −x with y=bw positive, B increment d common",
        "arbitrary spacings at δ=.01",
    )
    yield (
        "orderrecord",
        "order_test",
        ORDER_PAIR,
        "same-residue preloaded late C tester 1−x+y/2 with total incidence errors below y/4",
        "C register at tick 10n+5 for test section n",
        "late B alone gives positive register above τy/2, omitting listener makes both fire",
        "common C tester of strength one",
    )
    yield (
        "orderrecord",
        "order_gain",
        ORDER_PAIR,
        "early versus late B with identical listener before testing, diverging separations",
        "outgoing minus incoming squared distance in threshold units",
        "limit 2R_B plus squared moving C correction, distributed finite remote excess above R_B",
        "single-site power gain after the tester",
    )
    yield (
        "orderrecord",
        "order_raw",
        ORDER_PAIR,
        "small sup control and mean errors and small spatial square-norm signal errors around isolated turn schedule",
        "prescribed finite event classification and separated local port intervals",
        "strict classifications persist for sufficiently small errors by summable raw deviations along quiet tails",
        "two continuously turning loops under arbitrary disturbances",
    )
    yield (
        "electricquotient",
        "electric_rank",
        COMPETITION,
        "calibrated section with known scalar ports and controls, all six projections at all sites",
        "linear field directions recovered in successive passes",
        "6,12,13 at nonzero momentum with 15 hidden (7 fixed and 8 alternating), only 6 at DC",
        "one installed receiver alone",
    )
    yield (
        "electricquotient",
        "electric_hidden",
        COMPETITION,
        "exact means, identical scalar starts, insertions determined by electric histories and common controls",
        "difference confined to the joint kernel of the two contractions",
        "electric and trigger histories agree despite undetermined hidden stock",
        "initial means shifted at the origin",
    )
    yield (
        "meanread",
        "tagged_gate",
        CONTEST_BOX,
        "resolved minus-x at (1,1,0), ±.0005 G with .00033090 bias, origin bank-zero field means raised .01",
        "native h at tick five",
        "plus fires above 1e−8, minus and bias alone clip to zero, stored contrast alone is ambiguous",
        "same biased signs with unchanged means",
    )
    yield (
        "meanread",
        "tagged_inverse",
        CONTEST_BOX,
        "identical field in banks zero and nine, origin field means raised .01 only in zero",
        "signed six projections corrected by own means at ticks two and three across 19 shifts",
        "rank 28, three prepared origin reconstructions within 1.4e−14",
        "uncorrelated copies in the two banks",
    )
    yield (
        "detector",
        "detector_write",
        DETECTOR,
        "equal versus opposite signs with common prescribed delay, no probe",
        "settled current drop and outgoing squared norm above writer cost",
        "bright drop above 4.6e−15 and release above 2.3e−17, odd and absent writers leave current unchanged",
        "arbitrary incident profiles at matched power",
    )
    yield (
        "detector",
        "detector_aperture",
        DETECTOR,
        "matched bright and dark pair before probe contact",
        "squared field difference on a sufficiently large fixed remote annulus at common late section",
        "exceeds twice writer squared norm by more than 1e−17",
        "one remote field coordinate at a prescribed short time",
    )
    yield (
        "detector",
        "detector_read",
        DETECTOR,
        "preloaded inverse-density probe in same residue at sufficiently late T with strength 1e−7 or 1e−11",
        "raw signed minus-z projection at (0,0,3) tick 10(T+3)+2 versus dark or absent writer",
        "analytical bright gaps exceed 2.5e−26 and 2.5e−30 respectively, gentler read preserves separation",
        "arbitrary delay and independently chosen timing residue",
    )
    yield (
        "magneticsector",
        "magnetic_row",
        "Calibrated cubic wedge field, complete sections on infinite or periodic lattice",
        "field update Zz plus arbitrary e-wedge insertions, one calibrated residue",
        "24-tap negative-sector density G*z",
        "fixed at each site even with time-varying insertions, zero from blank electric-only access",
        "arbitrary gains during competition",
    )
    yield (
        "magneticsector",
        "magnetic_cost",
        TURN_BALL,
        "compact launch, prescribed compact neutral density σ, unrestricted finite aperture",
        "joint power at settled J and late mean dipole",
        "dipole J e_z minus first moment of σ, all costs strictly above E(J)+M(σ) within guard attainable",
        "wrapped moment or fixed support budget",
    )
    yield (
        "magneticsector",
        "magnetic_equality",
        TURN_BALL,
        "same compact launch conditions, prescribed σ and power E(J)+M(σ) inside guard",
        "attainment at equality",
        "exactly J=0 and Laurent divisibility of σ by 1−f",
        "dipole cancellation alone suffices",
    )
    yield (
        "magneticsector",
        "magnetic_rank",
        BIRTH,
        "typical startup, m specified present cycles, weighted first moments of the pulled-back limits",
        "joint linear rank before weak scaling",
        "10m+30 including three magnetic sums per phase, conditional density almost everywhere",
        "independence or a universal dipole formula for random infinite layouts",
    )

    yield (
        "currentrange",
        "range_compact",
        TURN_BALL,
        "one exact residue, compact nonblank launch with unrestricted finite support size",
        "joint section power, settled current J and late mean dipole",
        "exact range E(J)<N²≤.0025² with arbitrary dipole, equality only for the separate blank triple",
        "fixed aperture or compact stationary preparations only",
    )
    yield (
        "currentrange",
        "range_delta",
        TURN_BALL,
        "one exact residue, square-summable launch",
        "surplus N²−E(J) above minimum stationary cost",
        "at least .580²/7760 times summed squared transformed port defects, zero only on pure fixed state",
        "count all surplus as escaping radiation",
    )
    yield (
        "currentrange",
        "range_silent",
        TURN_BALL,
        "one exact residue, square-summable signal with absolute linear overlap ≤.0005266",
        "generated turns at late times",
        "eventual silence, no sufficient capture threshold inferred",
        "independent raw reference errors with the same allowance",
    )

    yield (
        "currentlocal",
        "local_kick",
        RESOLVED,
        "one nonzero sufficiently small port kick, finite component",
        "own-edge mean current divided by kick",
        "positive exactly on a directed cycle, at least 16/95 on a square and 1/3 on a reversal even after arbitrary remote changes retaining the cycle",
        "kick before resolution or nonlinear turn",
    )
    yield (
        "currentlocal",
        "local_projection",
        RESOLVED,
        "almost every sample of a stationary layout law, arbitrary locally converging completions",
        "fixed projection on a given localized input",
        "strong convergence controlled by finite inner and outer kernel tests including the collar",
        "uniform operator norm or nonlinear trajectory convergence",
    )
    yield (
        "currentlocal",
        "local_rank",
        BIRTH,
        "typical startup controls and m specified present cycles, restrict launch variables to a sufficiently large sample-dependent cube",
        "rank of linear mean current readings before weak scaling",
        "10m on main paths, hence all ten Fourier lines almost surely for independent continuous weak signals there",
        "one predetermined origin seed during competition",
    )
    yield (
        "currentlocal",
        "local_transient",
        BIRTH,
        "local background convergence with common growing-region decay constants and starting index, launches converging in exponential norm",
        "mean signal for common sufficiently weak scale",
        "convergence in norm after including the transient",
        "unrestricted distant changes during assembly",
    )

    yield (
        "compactloop",
        "compact_sum",
        COMPETITION
        + ", infinite lattice with fixed finite settled arrows, exact guarded sections",
        "compact initial field, one residue, subsequential mean current with signed area m",
        "far dipole coefficient of the averaged field",
        "m minus initial magnetic sum, zero for a compact fixed preparation",
        "instantaneous dipole fixed solely by current",
    )
    yield (
        "compactloop",
        "compact_surplus",
        RAW_LOOP,
        "pure stationary circulation with strictly positive surplus over minimum cost inside the guard, arbitrary square-summable tails",
        "allowed magnetic dipole coefficient with identical electric, deposit and port histories at equal cost",
        "all three components free by adding hidden fixed fields",
        "compact fixed preparations or minimum cost with no surplus",
    )
    yield (
        "compactnative",
        "compact_torus",
        CONTEST_BOX,
        "compact xy lift J=±.00072 or .0005, surrounding idle or seed 9853 active",
        "one native tick against exact stencil",
        "six raw residuals below 1.4e−16, four active next frames miss 1e−16 field tolerance",
        "all next-frame errors below 1e−16",
    )

    yield (
        "rawcurrent",
        "raw_stability",
        RAW_LOOP,
        "sufficiently small joint ℓ² wave perturbations and uniformly small control and pair mean errors",
        "future trajectory continuity and scattering",
        "stable with settling active currents and scattering modulo stationary and flipping spectators",
        "uniform nonsummable signal noise or periodic lattice",
    )
    yield (
        "rawcurrent",
        "raw_silence",
        RAW_LOOP,
        "per residue N+E≤.0025, initial |Q|≤.0002 and summed induced section error E≤.00001",
        "late nonlinear trigger",
        "eventually silent, quiet current still possible",
        "independent raw register perturbations ≤.00001",
    )
    yield (
        "rawcurrent",
        "raw_fixed",
        CONTEST_BOX,
        "single prescribed square, identical lifts of J=.001, −.001 or .0005",
        "whole state at one tick and active edges",
        "residual below 2e−16, four active edges at either larger magnitude sign and none at .0005",
        "infer periodic stability from a one-tick residual",
    )
    yield (
        "rawcurrent",
        "raw_word",
        CONTEST_BOX,
        "same square with four supplied sign words at |J|=.001",
        "signed returns and site contrast powers through tick ten",
        "periods 1,2,5,10 at 1e−13 with common powers within 2e−18, 11 of 22 nonreturns miss .0019",
        "infer ticking from powers or permanent activation alone",
    )

    yield (
        "fieldbirth",
        "birth_quiet",
        BIRTH,
        "almost every normalized draw and all sufficiently small positive ε depending on that draw",
        "newly computed h and late section comparison",
        "no new triggers, each residue approaches a quiet orbit on the selected layout in signal norm",
        "fixed positive cutoff uniform over all draws",
    )
    yield (
        "fieldbirth",
        "birth_current",
        BIRTH,
        "same draw-dependent weak regime with the entire assembly transient included",
        "signed local edge current averaged over all ticks",
        "almost surely nonzero on each finite directed cycle and zero on its attached trees",
        "current at every instant from a single compact seed",
    )
    yield (
        "fieldbirth",
        "birth_floor",
        BIRTH,
        "almost every draw with sufficiently small positive ε, after a launch-dependent transient",
        "bank-zero contrast norm in a sufficiently large fixed box",
        "strictly positive lower bound depending on the launch",
        "uniform lower bound on all cycles independently of location",
    )

    yield (
        "contestfield",
        "contest_choice",
        COMPETITION,
        "independent uniform [.1,1] inputs including duplicates, one idle label",
        "limiting winning layout",
        "almost surely unique per site, iid active fraction 6/7 by supplied symmetry",
        "arbitrary correlated or tied starts",
    )
    yield (
        "contestfield",
        "contest_seed",
        CONTEST_BOX,
        "7791 and matched raw perturbation through 100 ticks",
        "winner map and ten-tick frozen comparison",
        "same twelve two-cycles, all resolved by tick 15, transient norm change, final errors below 2.13e−16",
        "contrast conserved during competition",
    )
    yield (
        "contestfield",
        "contest_refusal",
        CONTEST_BOX,
        "all .6 through tick 30 or all .001 through tick two",
        "remaining contenders per site",
        "seven or zero respectively, neither a resolved idle choice",
        "classify unresolved as idle",
    )
    yield (
        "fieldbirth",
        "contest_raw",
        CONTEST_BOX,
        "four raw seeds 94001 through 94004 through tick 120, all ten phases",
        "resolved layout and computed h",
        "500 winners by tick 16, 35 pairs and two squares, no computed trigger",
        "general infinite-lattice selection from four trials",
    )
    yield (
        "fieldbirth",
        "contest_gram",
        CONTEST_BOX,
        "same four raw seeds, 111…120 against 101…110",
        "frozen current coefficients via full cycle Gram",
        "370 nonzero coefficients, two opposite signs to raw projections, changes below 1.52e−16",
        "instantaneous port signs or permanent currents inferred from finite overlap",
    )

    yield (
        "turnbudget",
        "budget_silent",
        TURN_BALL,
        "initial linear overlap |Q|≤.0002 including active stored amplitudes",
        "nonlinear activation after any number of returns",
        "eventual silence with possible quiet circulation, no deadline",
        "arbitrary overlap at the same norm",
    )
    yield (
        "turnbudget",
        "budget_current",
        TURN_BALL,
        "initial linear overlap exactly zero",
        "absolute settled current",
        "strictly below .000582",
        "remote field at finite distance without an overlap check",
    )
    yield (
        "turnbudget",
        "budget_drift",
        TURN_BALL,
        "all returns from launch including active stored amplitudes",
        "total absolute drift of the nonlinear overlap",
        "at most .001586427 with feedback below .420",
        "periodic five-cell cube",
    )
    yield (
        "turnprice",
        "price_quiet",
        PRICE,
        "initial linear overlap Q=0, even with stored amplitudes",
        "long-time incident magnitude and turn activity",
        "settles strictly below threshold and turns eventually cease, no uniform deadline",
        "zero final circulation inferred from silence",
    )
    yield (
        "turnprice",
        "price_barrier",
        PRICE,
        "initial |𝒜|≤2Tρ−7×10⁻⁷ including sufficiently remote field-only launches",
        "scalar along the history",
        "same bound despite repeated attempts, no active limiting current",
        "arbitrary initial overlap",
    )
    yield (
        "turnprice",
        "price_minimum",
        TURN_BALL,
        "prepared fixed solutions with |J|>2ρ",
        "infimum norm and example",
        "2ρ√T between .00109405 and .00109406, J=.00072 attainable below .0012",
        "formation at the same cost from zero overlap",
    )
    yield (
        "turnprice",
        "price_release",
        TURN_BALL,
        "pure settled square family and weak opposed inputs on an interior positive active background",
        "fixed cost derivative with respect to scalar 𝒜",
        "dE/d𝒜=2J, integrated over the lost interval for excess outgoing squared norm",
        "mechanical energy inferred from local port reads",
    )

    yield (
        "turnescape",
        "turn_volume",
        TURN_BOX,
        "strictly active stationary solution",
        "finite signal-sector stability",
        "unstable by local volume expansion, strictly silent fixed states stable by local isometry",
        "threshold equality",
    )
    yield (
        "turnescape",
        "turn_modal",
        TURN_BOX,
        "five-cube minimum current states J=.001 and .0005",
        "moduli above 1+10⁻¹⁰ on 153-dimensional cyclic tangent",
        "152 then zero numerically, exact determinant greater than one then equal to one",
        "infinite-lattice expansion inferred from finite moduli",
    )
    yield (
        "turnescape",
        "turn_gain",
        TURN_BALL,
        "transformed port u=P⁻¹(p) and quiet resolvent R",
        "observed departure g=u+a on every prefix",
        "weighted resolvent (1−t)R bounded by 3100, feedback norm ≤.671 times g norm",
        "uniform bound on R including its fixed atom",
    )
    yield (
        "turnescape",
        "turn_settle",
        TURN_BALL,
        "arbitrary signal within sector including permanent turns",
        "complete sections in joint norm",
        "convergent stationary current plus free ±1 spectators and escaping moving wave",
        "full local settlement ignoring alternating spectators",
    )
    yield (
        "turnescape",
        "turn_stable",
        TURN_BALL,
        "signal perturbations remaining in the ball, fixed controls and layout",
        "continuity in supremum over all future sections",
        "trajectory stability including strictly active stationary solutions, no selected attracting amplitude",
        "open raw stability to changing means or flags",
    )
    yield (
        "turnescape",
        "turn_opposed",
        TURN_BALL,
        "minimum positive strictly active fixed current strictly inside guard plus nonzero sufficiently small Z* A(e_i−e_j) at distinct ports",
        "settled signed current and escaping squared norm",
        "current strictly lowered with loss O(perturbation norm²), outgoing stock exceeds added stock",
        "arbitrary incident perturbation or force measurement",
    )

    yield (
        "loopfield",
        "loop_local",
        LOOP,
        "unit edge convention and signed area m",
        "deposit D and electric wedge projection",
        "zero deposit and exactly local E from the first wedge",
        "arbitrary added free stationary fields",
    )
    yield (
        "loopfield",
        "loop_dipole",
        LOOP,
        "fixed shape at distance R in unit direction n",
        "cyclic B field",
        "(3nnᵀ−I)m/(4πR³)+O(R⁻⁴) in section units",
        "mechanical moment identification",
    )
    yield (
        "loopfield",
        "loop_overlap",
        LOOP,
        "two fixed shapes with areas m₁,m₂ separated by Rn",
        "off-diagonal fixed-state Gram entry",
        "m₁ᵀ(3nnᵀ−I)m₂/(4πR³)+O(R⁻⁴)",
        "sign by leading order when contraction vanishes",
    )
    yield (
        "loopfield",
        "loop_sign",
        LOOP,
        TWO,
        "overlap t for equal then reversed orientation",
        "z positive then negative, x negative then positive for D≥3, x at two negative for both",
        "arbitrary off-axis separations",
    )
    yield (
        "loopfield",
        "loop_near",
        LOOP,
        "square translated two sites along x from source corner, either circulation",
        "cyclic Bz at displacement versus fixed overlap",
        "Bz positive and overlap negative in both orientations",
        "interchange the local field and overlap as sign tests",
    )
    yield (
        "loopfield",
        "loop_write",
        TRIGGER + ", infinite lattice with " + TWO,
        "absolutely continuous incidence near layout-specific onset, unique event on first square",
        "settled current ratio j₂/j₁",
        "−t/T_square with no trigger on second square, radiative part cancels outside causal reach",
        "instantaneous remote signal or force",
    )

    yield (
        "triggerport",
        "trigger_guard",
        TRIGGER,
        "no later inputs, threshold on masked field amplitude a",
        "joint squared contrast norm and blank speed",
        "section norm conserved, limiting blank speed 1/20 sites per raw tick",
        "arbitrary initial reference noise",
    )
    yield (
        "triggerport",
        "trigger_panel",
        TRIGGER,
        "820 species relaxed graph on five cubed torus, thirteen saved starts",
        "65 section frames and active outputs through tick 40",
        "six hits, four at tick 5 and two at tick 35, independent peak below 6.23e−16, both rejected loads retained",
        "native demonstration of writing from infinite separation",
    )
    yield (
        "entryangle",
        "trigger_window",
        ENTRY,
        "quiet port correlations after fixed subtraction at lags −32 through 32",
        "largest absolute competitor",
        "157/512+b at origin lags ±4",
        "numerical maximum across all integer times",
    )
    yield (
        "entryangle",
        "trigger_floor",
        ENTRY,
        INCOMING,
        "infimum incident squared norm for a write",
        "N_*²=(347/3171942400)/r with strict silence at and below it",
        "input with pre-existing stationary overlap",
    )
    yield (
        "entryangle",
        "trigger_event",
        ENTRY,
        INCOMING + ", sufficiently small positive δ=N²/N_*²−1",
        "conditional on first crossing",
        "one event writes nonzero current, remaining signal scatters, no effective upper endpoint for δ",
        "every above-threshold norm guarantees a hit",
    )
    yield (
        "entryangle",
        "trigger_efficiency",
        ENTRY,
        INCOMING + ", δ=N²/N_*²−1 tends to zero from above",
        "maximum retained fraction divided by δ²",
        "limit bτ²/r in [9.148548288787,9.148548288788] ×10⁻¹⁴",
        "fixed excess efficiency or finite precision detection",
    )
    yield (
        "entryangle",
        "trigger_match",
        ENTRY,
        "near onset, finite remote coherent launch from separated pieces filtered by V²−I before independent piece signs",
        "existence at identical site powers and zero flat projections",
        "arbitrarily distant single-event write and matched complete escape",
        "fixed small aperture or unprepared alignment",
    )
    yield (
        "entryangle",
        "trigger_random",
        ENTRY,
        "empty central radius tends to infinity, independent fair signs on prescribed disjoint blocks of bounded diameter or vanishing maximum block norm",
        "probability of any trigger over the whole future",
        "tends to zero without any independence between arrival times",
        "arbitrary correlated signs or growing norm",
    )
    yield (
        "entryangle",
        "trigger_sparse",
        ENTRY,
        "bounded count of occupied launch cells all receding arbitrarily far",
        "first trigger at any future time",
        "eventually excluded even with coordinated signs",
        "increasing number of occupied cells",
    )

    yield (
        "cyclecapture",
        "selector_rule",
        SELECTOR,
        "section-aligned signals with √2 times joint contrast norm below U",
        "signed update and section norm",
        "one oriented quarter-turn exchange or passive p sign flip, joint norm preserved",
        "independent raw rail errors or multiple active signs at one site",
    )
    yield (
        "cyclecapture",
        "selector_finite",
        SELECTOR,
        "strictly audited relaxed species on five cubed torus, fifteen saved starts, six sections",
        "integer comparison of normalized z,p,q and j",
        "105 frames and 90 gate arrays below 7.81e−13, nonzero floating blank leakage",
        "infinite random medium capture inferred from one mask",
    )
    yield (
        "cyclecapture",
        "cycle_projection",
        CYCLES,
        "blank field and finite active kick u, cycle matrix L and full current Gram T",
        "squared orthogonal projection on stationary currents",
        "b* T⁻¹ b for b=L* u/2, zero without cycles",
        "independent per-cycle costs despite cross terms",
    )
    yield (
        "cyclecapture",
        "cycle_floor",
        CYCLES,
        "nonzero current projection with norm a",
        "signal norm in some fixed finite box",
        "at least a/2 at every section by conserved overlap",
        "stability against arbitrary flag or raw background changes",
    )
    yield (
        "cyclecapture",
        "cycle_scatter",
        CYCLES,
        PLANAR_KICK,
        "local settlement and outgoing field",
        "only fixed currents survive locally, excess scatters in norm to moving sheets even with reciprocal pairs",
        "arbitrary nonplanar layout",
    )
    yield (
        "cyclecapture",
        "cycle_fraction",
        CYCLES,
        PLANAR_KICK + ", single isolated cycle, equal aligned amplitudes",
        "retained squared fraction",
        "pair 0.381816555158–0.381816555159, square 0.365583592122–0.365583592123, balanced signs give zero at identical site powers",
        "finite torus late fraction",
    )
    yield (
        "cyclecapture",
        "cycle_single",
        CYCLES,
        PLANAR_KICK + ", square with only one port kicked",
        "retained squared fraction",
        "0.091395898030–0.091395898031 on cycle and zero after omission of another edge",
        "retention inferred from impulse magnitude alone",
    )
    yield (
        "cyclecapture",
        "cycle_forest",
        CYCLES,
        PLANAR_KICK + ", proper subset of simple cycle before launch",
        "all reallocations of active kick norm",
        "radiate completely",
        "kick retained on inactive sign-flipping sites",
    )
    yield (
        "cyclecapture",
        "cycle_delete",
        CYCLES,
        "altered continuation on a planar xy forest with in-plane arrows after deleting a partner",
        "stored amplitudes",
        "active ports decay, detached inactive ports flip forever, static field remnant allowed",
        "autonomous partner loss inferred from an edited continuation",
    )
    yield (
        "cyclecapture",
        "cycle_far",
        CYCLES,
        "normalized launches tending weakly to zero with layout held fixed",
        "fraction projected on stationary currents",
        "tends to zero",
        "time-dependent changes to selected arrows",
    )

    yield (
        "pulseinverse",
        "pulse_moments",
        PULSE_LAYOUT,
        "signed uniform B-only input and read at normal n after broad-packet limit",
        "second and fourth cosine moments with J=n×",
        "M=JᵀSJ and MCM including coincident frequencies",
        "finite early raw ticks before taking the limit",
    )
    yield (
        "pulseinverse",
        "pulse_inverse",
        TENSORS,
        "three coordinate normals and signed B moments in each transverse plane",
        "ambient Jacobian rank of second and fourth readings",
        "twelve by smooth inversion even at proportional tensors",
        "fixed precision guarantee for small fourth moments",
    )
    yield (
        "pulseinverse",
        "pulse_minimum",
        TENSORS,
        "two normals n,w only, unrestricted open interior",
        "ambiguity of entire leading B return at those normals",
        "independent small multiples of nwᵀ+wnᵀ in each tensor",
        "known scalar isotropic family",
    )
    yield (
        "pulseinverse",
        "pulse_speed",
        TENSORS,
        "symmetric squared speed data over all directions",
        "effective ambiguity and ambient ranks",
        "reciprocal scaling and optional exchange subject to admissibility, rank eleven on distinct rays and six on proportional rays",
        "microscopic realization of every transformed pair",
    )
    yield (
        "pulseinverse",
        "pulse_dual",
        TENSORS,
        "noncommuting test pair and dual (C/3,3S)",
        "static x costs at identical speeds",
        "79/200 and 5183/11980 separated by signed B return",
        "two demonstrated native layouts",
    )
    yield (
        "pulseinverse",
        "pulse_single",
        TENSORS,
        "both transverse speeds coincide at every normal",
        "criterion and static cost times normalized squared speed",
        "C=αS and product α det(S), isotropy also needs scalar S",
        "coincidence at only one normal",
    )
    yield (
        "pulseinverse",
        "pulse_folded",
        SQUARE,
        "both orientations, five normals, grouped zero-momentum derivative eigenspaces",
        "B-only reconstruction from three axes",
        "A=diag(10/7,10/7,1), C=diag(1,1,127/121), circulation sign unresolved",
        "distinguish loop sign using leading B alone",
    )
    yield (
        "freearrows",
        "arrow_static",
        ARROWS,
        "stationary unit harmonic modulo active transfers, bulk limit",
        "static cost ratio K",
        "1/(1+χ) strictly decreases with p including the full occupancy endpoint",
        "arbitrary correlated arrow clusters",
    )
    yield (
        "freearrows",
        "arrow_cone",
        ARROWS,
        "fixed smooth effective packets on bounded macroscopic intervals",
        "both squared speeds relative to blank in section units",
        "V=K(1+β) independent of direction with 0<K<V<1",
        "native four-tick calibration of the padded selector",
    )
    yield (
        "freearrows",
        "arrow_total",
        ARROWS,
        PULSE,
        "stationary fraction R of total squared contrast including ports",
        "R=β/(1+β), V(1−R)=K",
        "late microscopic limit at fixed packet scale",
    )
    yield (
        "freearrows",
        "arrow_projection",
        ARROWS,
        PULSE,
        "stationary squared norm of the uniform B projection relative to initial stock",
        "R² because its signed amplitude factor is R",
        "arbitrary longitudinal launch",
    )
    yield (
        "freearrows",
        "arrow_area",
        ARROWS,
        "stationary square-integrable cycle currents with finite inverse cost",
        "area coefficient β and static susceptibility χ",
        "0<β≤77725p⁴/255552 and χ≥p/(12G₀)",
        "assigned independent loop currents without a finite-cost field",
    )
    yield (
        "freearrows",
        "arrow_dilute",
        ARROWS,
        "bulk then dilute limit",
        "(1−K)/p and (1−V)/p, then (V−K)/p⁴ and R/p⁴",
        "first two tend to 1/(12G₀), latter two to 2/(6⁴T_square) in [.0005641722100651,.0005641722100652]",
        "exact finite-density power law",
    )
    yield (
        "freearrows",
        "arrow_integral",
        "infinite cubic free inverse on one isolated xy loop",
        "unit circulating edges and port cost one",
        "minimum fixed squared norm and independent order-192 quadrature",
        "T_square in [2.7353525200485758,2.7353525200485759], both quadrature prices outside directed intervals within 1e−13",
        "periodic two-cube price",
    )
    yield (
        "freearrows",
        "arrow_square",
        SQUARE,
        "both circulation orientations at five specified normals",
        "signed area coupling and two speeds",
        "reversal changes mixed sign and preserves speeds, T=121/48, ten signed and twenty modal comparisons",
        "random native trajectories",
    )
    yield (
        "signmedium",
        "wrap_visible",
        WRAP,
        "leading uniform electric and cyclic wedge projection",
        "phase speeds along unit normal n per section",
        "1/2 and |n_x|/2 with no fixed uniform electric x component",
        "all eigenmodes of the full folded operator",
    )
    yield (
        "signmedium",
        "wrap_cost",
        WRAP,
        "unit uniform deposit modulo unrestricted active transfers",
        "minimum field cost multiplied by |k|² as k tends to zero",
        "zero along k_x≠0 and one on k_x=0",
        "transfers uniformly bounded in target units",
    )
    yield (
        "signmedium",
        "wrap_hidden",
        WRAP,
        "m≥2 and n_x nonzero, full first derivative on fixed states",
        "extra pairs outside leading uniform read",
        "m−1 pairs from zero-sum line currents with speed divided by |n_x| in [1/√12,1/2)",
        "uniform readings alone",
    )
    yield (
        "signmedium",
        "wrap_modal",
        WRAP,
        "two complete lines in period two cube, diagonal then adjacent",
        "extra speed squared divided by n_x²",
        "1/9 then 7/72 despite identical leading uniform response",
        "line placement inferred from uniform speed alone",
    )
    yield (
        "signmedium",
        "iid_gradient",
        IID,
        "stationary square-integrable fields with exact active gradient −1",
        "minimum squared gradient-field cost χ in closure",
        "p/[4G₀(1−p)] ≤ χ ≤ 4p/(1−p)² from flat indicator and run length",
        "arbitrary correlated signs of density p",
    )
    yield (
        "signmedium",
        "iid_static",
        IID,
        "stationary variational unit harmonic with free active redistribution and k=rn",
        "limit of r² times minimum field cost",
        "1/(1+χ n_x²) by exact constrained gradient approximation",
        "bounded raw realizability of every stationary competitor",
    )
    yield (
        "signmedium",
        "iid_packet",
        IID,
        "prescribed smooth compact envelopes on six fixed directions over bounded macroscopic times",
        "mean square and almost sure envelope convergence, phase speeds per section",
        "1/2 and √(n_x²+κ(1−n_x²))/2 with κ=1/(1+χ), strictly split off axis",
        "operator norm convergence over all launches",
    )
    yield (
        "signmedium",
        "iid_dilute",
        IID,
        "bulk scale first, then density tends to zero",
        "first fractional transverse speed reduction per density",
        "1/(8G₀) in [.8749658300,.8749658301], matching periodic single-edge dilution with twice this axial cost reduction coefficient",
        "exact equality between periodic and random media at finite density",
    )
    yield (
        "reactor",
        "port_native",
        "244-coordinate graph at prescribed means, flags and four-tick section",
        "15 starts on five cubed torus at .001",
        "1800 scaled comparisons",
        "six misses at 2e−12, all within 3e−12",
        "infinite-lattice asymptote",
    )
    yield (
        "reactor",
        "port_cross",
        "native matched +x port active at origin",
        "edge two sites away on x or y, five cubed torus",
        "first three scaled currents",
        "0, −1/32, then +1/128 axial or −3/256 transverse",
        "freely translating port",
    )
    yield (
        "portsettle",
        "port_average",
        PORTS,
        "any finite arrangement",
        "Cesàro limit of integrated current",
        "−G⁻¹A*Fz₀",
        "ordinary convergence from unitarity alone",
    )
    yield (
        "portsettle",
        "port_trace",
        PORTS,
        PLANES,
        "port and current sequences",
        "square summable with ordinary convergence of cumulative current and free evolution of remaining field including negative flat data",
        "pure traveling asymptote for arbitrary negative flat data",
    )
    yield (
        "portsettle",
        "port_release",
        PORTS,
        PLANES + ", blank field and pure port input",
        "integrated current and late power",
        "zero limiting current integral, all power radiates",
        "general incoming field with hidden fixed components",
    )
    yield (
        "portsettle",
        "port_static",
        PORTS,
        "one active origin and displaced unit edge two sites away",
        "integrated response",
        "positive axial and negative transverse, self quadrature below unrounded enclosure despite agreement at 1e−15",
        "periodic image sum",
    )
    yield (
        "reactioncone",
        "port_cell",
        FOREST,
        "unit zero harmonic modulo edge redistributions, fixed cell",
        "scaled stationary minimum and slow squared speeds in units c²",
        "1/(nᵀS⁻¹n) and nonzero eigenvalues of −KSK",
        "cycle of active edges wrapping the cell",
    )
    yield (
        "reactioncone",
        "port_period",
        FOREST,
        "one +x edge per two cubed cell",
        "nonuniform Gram, susceptibility and x weight",
        "7/48, 3/14 and 14/17",
        "uniform all-active cell",
    )
    yield (
        "reactioncone",
        "port_uniform",
        "uniform all-active +x section, 29-dimensional Bloch matrix",
        "zero momentum",
        "fixed and negative unit multiplicities and fixed electric x weight",
        "11, 16 and zero",
        "regular positive nonuniform Gram",
    )
    yield (
        "readpole",
        "shell",
        READ,
        TUBE + ", subsequential moving average has total q",
        "liminf of unnormalized annular vector power on r<|k|<2r divided by r",
        "at least 4π|q|² without any vector recurrence",
        "arbitrary gain between scalar and vector moments",
    )
    yield (
        "readpole",
        "recurrence",
        READ,
        TUBE + ", QE confined to the same tube throughout the history, " + FACTORS,
        "mean signed reading in continuous compact moving windows equal to one on the discrepancy tube",
        "tends to zero including repeated anisotropic factors",
        "inferred solely from leading speed or a few launch columns",
    )
    yield (
        "readpole",
        "readpole_analytic",
        READ,
        TUBE + ", QE confined to the same tube throughout the history, " + FACTORS,
        "subsequential moving-average Fourier vector near zero",
        "has a bounded analytic representative without specifying hidden dynamics",
        "an additional factor vanishing at DC without the specified wave form",
    )
    yield (
        "readpole",
        "columns",
        "three-coordinate f=0 companion with independent half multiplier, read first plus fourth coordinate",
        "test (X−1)(X²+1) on all initial columns",
        "row residual",
        "zero on first three and −5/8 on fourth, removable by a gapped factor",
        "extra pole proves net transport",
    )
    yield (
        "filterlaw",
        "unit",
        FILTER,
        ACOUSTIC,
        "action on both original unshifted branches",
        "one nonzero integer power Z^m with speed |m|/2",
        "unresolved transmission combining shifted and unshifted sectors",
    )
    yield (
        "filterlaw",
        "track",
        FILTER,
        ACOUSTIC
        + ", bounded square norm and discrepancy confined within R of (n+1)v at fixed v≠0",
        "mean signed deposit in continuous compact moving windows equal to one on radius R+1",
        "zero even for arbitrary internal activity",
        "additional temporal registers or matrix-valued filter",
    )
    yield (
        "filterlaw",
        "shifted",
        SHIFTED,
        "n=3m+j, j=0,1,2, unit linear amplitude",
        "signed deposit",
        "δ at m e₁ minus δ at origin with a lasting charge-free shifted transient",
        "global square-norm convergence to just two profiles",
    )
    yield (
        "filterlaw",
        "read",
        SHIFTED,
        "independent axial vector impulse in the same exterior, resolved by S eigenspaces",
        "squared shifted fraction of an axial vector impulse near zero on its axis",
        "3k_i²/16 at leading order, invisible in the zeroth order limit",
        "frequency alone resolves the f=0 crossing",
    )
    yield (
        "filterlaw",
        "stages",
        SHIFTED,
        "freely expanded paired banks, common depth d, prepared phase and sufficiently small amplitude",
        "conditional staged realization",
        "signal speed 1/(2d) and marker speed 1/(3d) per native tick",
        "compiled and replayed native graph",
    )
    yield (
        "driftpower",
        "storage",
        MATCH,
        "Dz equals sum of marker phases",
        "nonincreasing quadratic storage equivalent to joint squared norm",
        "free residual and marker stocks plus integral |Σ exp(−ijk₁/P)p̂_j|²/g",
        "residual and ordinary marker norms alone",
    )
    yield (
        "driftpower",
        "gain",
        MATCH,
        "unrestricted initial contrast data",
        "operator norm at n ticks",
        "order n despite bounded single point-marker trajectory",
        "linear growth of every localized pulse",
    )
    yield (
        "driftpower",
        "opposing",
        DRIFT,
        "two independent prescribed unit-edge marker banks of distinct velocities with only total matching",
        "operator norm on total-matched contrast data",
        "linear growth witnessed by opposite broad marker arrays",
        "equal velocities or reacting marker dynamics",
    )
    yield (
        "driftpower",
        "local",
        MATCH,
        "all matched contrasts including arbitrary magnetic data, only electric divergence moves",
        "translation-invariant uniformly coercive bounded quadratic storage decreasing over each period",
        "no symbol continuous at zero",
        "restriction to divergence-free magnetic data",
    )
    yield (
        "driftpower",
        "symmetry",
        "leading two-vector pencil H(v,u), speed c>0",
        "all real directions and unrestricted six components",
        "positive constant real symmetrizer",
        "exactly when u=v and |v|<c, unique up to scale",
        "sufficiency for a discrete local storage",
    )

    yield (
        "lossmotion",
        "release",
        MARKER,
        "blank pair field, single signed marker ±.001 at origin phase zero",
        "signed deposit at tick n",
        "marker amplitude times δ_floor(n/6)e₁ minus same amplitude at origin, field norm below .026",
        "autonomous choice of direction or mechanical reaction",
    )
    yield (
        "lossmotion",
        "dissipate",
        DRIFT,
        "free compact field without marker",
        "squared response in regions separated from zero velocity",
        "vanishes despite leading long-wave speed one quarter",
        "unrestricted transmission inferred from leading velocity",
    )
    yield (
        "lossmotion",
        "account",
        MARKER,
        "steady moving profile at phase zero",
        "pair stock balance per period",
        "positive loss replenished by injection with interference, no marker depletion",
        "conserved mechanical work",
    )
    yield (
        "driftfield",
        "integrable",
        DRIFT,
        "unit L point injection with one-cell shift every integer P ticks",
        "square-summable translating field",
        "exactly P≥4 including the axial endpoint",
        "fixed neutral dipole shares the same threshold",
    )
    yield (
        "driftfield",
        "subsonic",
        DRIFT,
        "phase-zero unit moving solution at P=6",
        "far E magnitude relative to static at equal distance",
        "axial 5/9 and transverse 3/√5",
        "inertial mass or a force law",
    )
    yield (
        "driftfield",
        "feedback",
        DRIFT,
        "uniformly bounded field square norm, update discrepancy within R of (n+1)v, fixed |v|>1/4",
        "mean signed deposit in compact continuous moving windows equal to one on the R+1 ball",
        "tends to zero even with arbitrary interior feedback",
        "speed exactly one quarter or a net-neutral structure",
    )

    yield (
        "mobileflux",
        "window",
        MOBILE,
        COMPACT,
        "mean signed deposit in any continuous compact moving window equal to one on the closed R+1 ball",
        "tends to zero without assuming confined waves or distant neutrality",
        "a single finite track or unsigned response",
    )
    yield (
        "mobileflux",
        "sequence",
        MOBILE,
        COMPACT
        + ", finite tracks with common bounds and durations tending to infinity",
        "mean signed reading for the same admissible moving window",
        "tends to zero without an effective lifetime bound",
        "growing defect radius or changing velocity",
    )
    yield (
        "mobileflux",
        "total",
        MOBILE,
        COMPACT + ", deposit confined to a fixed moving ball",
        "conserved total signed deposit",
        "zero",
        "exclusion of neutral composites",
    )
    yield (
        "mobileflux",
        "tight",
        MOBILE,
        "update discrepancy uniformly summable with exponential distance weight of rate above two about (n+1)v, deposit independently uniformly summable and tight about nv",
        "conserved total signed deposit",
        "zero",
        "exponential tail alone substituted for compact support in the window test",
    )

    yield (
        "fluxread",
        "corners",
        LINE,
        "stationary packets concentrated near nonzero zero-or-π corners",
        "uniform-in-time spatial square-norm vector errors",
        "no bounded scalar recovery from the vector history",
        "exact compact identifiability guarantees stable recovery",
    )
    yield (
        "fluxread",
        "localread",
        LINE,
        "arbitrary compact launches, translated pair-vector read E at ticks 0,2,4",
        "E₄+(2−4f²)E₂+E₀",
        "i sin(k) q componentwise",
        "a finite local determination of q itself",
    )
    yield (
        "fluxstock",
        "velocity",
        PAIR,
        "pair-vector impulse on a regular nonzero mode with 0<ω<π",
        "stationary projection from the three even samples",
        "4∇ω ∇ωᵀ",
        "zero momentum",
    )
    yield (
        "fluxstock",
        "immobile",
        PAIR,
        "pair block Z, W=e∧Se",
        "q=2W†Z",
        "fixed at each site on every tick",
        "moving source or mechanical force",
    )
    yield (
        "fluxstock",
        "settle",
        LINE,
        "pair launch e∧b, including compact strings",
        "uniform spatial error from the minimum squared-norm field for initial q",
        "tends to zero with conserved excess squared norm",
        "hidden flat components or finite periodic recurrences",
    )
    yield (
        "fluxstock",
        "cost",
        LINE,
        "opposite deposits ±Q at large separation R",
        "separation-dependent part of minimum squared norm",
        "−Q²/(2π|R|)+O(Q²|R|⁻³)",
        "work or mechanical potential calibration",
    )
    yield (
        "fluxstock",
        "transient",
        "78-coordinate graph near the uniform positive background",
        "small mean and reference errors with small square-summable signals",
        "deposit changes in spatial square norm",
        "summable, hence strong settlement of q",
        "q exactly conserved through mean disturbances",
    )
    yield (
        "fluxread",
        "scalar",
        LINE,
        "finite-stencil translation-invariant linear scalar conserved each tick, determined by all translated vector histories on compact inputs",
        "possible scalar",
        "Laurent multiple of q",
        "all conserved hidden reads",
    )
    yield (
        "fluxread",
        "unit",
        LINE,
        "same observable and conserved scalar with compact realizations of every compact neutral target up to small scaling",
        "remaining choice",
        "nonzero scale and translation of q",
        "noncompact preparations allowed",
    )
    yield (
        "fluxread",
        "screen",
        PAIR,
        "symmetric hidden invariant mixed into q with nonzero weight ε on continuous torus",
        "squared read norm floor",
        "min(3,96ε²) while vector transfer is unchanged",
        "hidden invariant alone uniformly nonzero",
    )
    yield (
        "fluxread",
        "rates",
        LINE,
        "collocated vector impulses and reads at generic momentum, effective limit along nonzero rays",
        "visible ranks every tick, even strobe and effective center",
        "11, 7 and 5 respectively",
        "rank eleven on every axis",
    )

    yield (
        "memorysize",
        "visible",
        MEMORY,
        RETAIN,
        "complex block Hankel rank at fixed nonzero k",
        "odd and at least five",
        "rank one at a single momentum",
    )
    yield (
        "memorysize",
        "minimal",
        MEMORY,
        RETAIN
        + ", full Hankel rank at most six on an open set, calibrated moving speed c",
        "effective calibrated impulse",
        "rank five and P_L + cos(c|k|t) P_T without assuming collocation",
        "rank cap on axis and body only",
    )
    yield (
        "memorysize",
        "seven",
        "symbolic 18-state curl and three acoustic copies, 110-coordinate proposed wiring",
        "collocated mix with curl weight 0<w<1, normalized speed",
        "stationary rank, visible rank and parallel second moment at unit momentum",
        "one, seven and 1−w respectively",
        "native 110-coordinate trajectory or generic formation",
    )
    yield (
        "memorysize",
        "decoder",
        "scalar deposition −ikᵀJ from arbitrary integrated vector J",
        "exact retained P_L J for all nonzero k",
        "linear decoder from this scalar alone",
        "ik/|k|² requires unbounded long-wave gain",
        "independent distributed memory",
    )
    yield (
        "fieldchoice2",
        "selection",
        "effective symmetric linear center, collocated orthonormal vector impulse and read with signed permutation covariance",
        "all preparations predicted by value and first derivative, rank-one mean on axis, face and body, independently matched visible speed c",
        "effective impulse transfer",
        "P_L + cos(c|k|t) P_T, fixing all ten speed-normalized moments",
        "same stationary ranks and fastest speed without history closure",
    )
    yield (
        "fieldchoice2",
        "branch",
        "effective symmetric linear center with signed permutation covariance and history closure",
        "rank-one retention on axis and face, nonzero transverse scale a",
        "body determinant before checking its rank",
        "zero or 4a³, a discrete ambiguity",
        "axis and face already force the transverse projector",
    )
    yield (
        "allways",
        "regions",
        "20-coordinate unary axial control",
        "infinite prepared paired lattice, sufficiently small equal point impulse",
        "limiting normalized squared signal in open velocity windows meeting the speed 1/2 sphere",
        "positive in every such window",
        "fixed-size positive-threshold detection in every direction",
    )
    yield (
        "onevelocity",
        "directions",
        STABLE,
        "compact weak inputs, positive regional squared limsup outside neighborhoods of any finite drift list",
        "entrywise absolute tap sum after every fixed grouping",
        "radius strictly above one in every fixed cell basis",
        "full dimensional velocity hull alone",
    )
    yield (
        "onevelocity",
        "aperture",
        STABLE,
        "fixed square summable launch and bounded finite stencil observation",
        "nonvanishing fixed aperture subsequences at limiting velocities",
        "only a finite list of affine sheet slopes",
        "adaptive threshold or nonlinear relay",
    )
    yield (
        "onevelocity",
        "scalarcell",
        STABLE,
        "one scalar per translation cell at fixed period",
        "persistent ballistic drifts",
        "at most one",
        "one species with a larger spatial period",
    )
    yield (
        "basincover",
        "replica",
        "179 periodically repeated second cycle on the infinite line",
        "unfolded derivative, both phases, 65 distinct offsets",
        "compact weak response",
        "exponential decay despite attraction of the medium",
        "formation on the line from the two-site ring seed",
    )
    yield (
        "allways",
        "raw",
        "20-coordinate unary axial control",
        "small raw perturbations in the positive branch with bounded small signal norm",
        "background recovery",
        "duplicate references agree after one tick and normalize after two, means contract locally while contrasts can persist",
        "global attraction to zero contrast",
    )
    yield (
        "allways",
        "banks",
        "52-coordinate acoustic and 40-coordinate curl controls",
        "three simultaneous banks, one strobe per three ticks, prepared normalized signals",
        "leading cone and polarization",
        "same speed 1/3 per tick with different axial responses",
        "common finite wavelength dispersion",
    )
    yield (
        "samesignal",
        "wedge",
        "78-coordinate simultaneous axial and exterior-square control",
        "same momentum, supplied collocated uniform wedge and axial contrasts",
        "moving frequency comparison",
        "equal group speeds with additional π-shifted branches in the exterior square",
        "absolute phase equivalence",
    )
    yield (
        "samesignal",
        "mix",
        "78-coordinate simultaneous axial and exterior-square control",
        "effective one-center, collocated blend of weights a and 1−a",
        "fourth moment minus squared second moment",
        "a(1−a)|k|⁴ I/16",
        "direct finite frequency evaluation without center projection",
    )
    yield (
        "fieldchoice2",
        "hidden",
        MOMENT,
        "equal mixture of transverse copies at speeds one and one half",
        "unit transverse second moment and fourth defect",
        "5/8 and 9/64 despite identical stationary rank",
        "stationary rank fixes speed multiplicity",
    )
    yield (
        "onevelocity",
        "unique",
        TAPS,
        "irreducible entrywise absolute sum of radius one",
        "nonexponential compact impulse transport",
        "only the Perron drift is possible",
        "signed radius alone",
    )
    yield (
        "onevelocity",
        "finite",
        TAPS,
        "power-bounded absolute sum, reducible allowed",
        "point impulse speeds",
        "exponential decay outside neighborhoods of finitely many critical drifts",
        "spectral radius bound allowing Jordan growth",
    )
    yield (
        "onevelocity",
        "four",
        TAPS,
        "power-bounded absolute sum, opposite nonzero impulse drifts and rank-two quadratic static residue on one generic punctured invertible ray",
        "critical components",
        "at least four",
        "two channel names on different rays",
    )
    yield (
        "onevelocity",
        "hull",
        TAPS,
        "signed taps, max real-momentum spectral radius M(0)=1",
        "convex hull of subsequential unit exponential rate velocities",
        "subdifferential at zero of log M(s) for complex shift +is",
        "every interior velocity realized",
    )
    yield (
        "onevelocity",
        "walk",
        "paired free walk (.6,.8)",
        "absolute grouping after n signed steps",
        "velocity hull",
        "[−.6,.6] with both endpoints attained",
        "entire moving clock",
    )
    yield (
        "poleflight",
        "time",
        STABLE,
        "bounded step from rest, static magnitude at least a/|k|² with fixed a>0",
        "time for a fixed positive fraction",
        "Ω(|k|⁻²) if attained",
        "preloaded steady mode",
    )
    yield (
        "poleflight",
        "center",
        STABLE,
        "ε-scaled discounted response at εk and εs, s>0, projected one-center",
        "limit",
        "C(sI+iH(k))⁻¹B",
        "unfiltered native two-frame impulse",
    )
    yield (
        "poleflight",
        "static",
        STABLE,
        "finite ε²-scaled static limit on a fixed ray with punctured inverse",
        "limiting transfer rank",
        "at most dim ker H(k)",
        "singular along the ray",
    )
    yield (
        "fluxpair",
        "poles",
        VECTOR,
        "bounded limiting group, rotation and inversion symmetry, only visible poles 0,±ic|k|, common instantaneous map, retained longitudinal unit, no retained transverse or traveling longitudinal residue",
        "transverse transfer",
        "s/(s²+c²|k|²)",
        "unmeasured longitudinal traveling residue",
    )
    yield (
        "fluxpair",
        "size",
        VECTOR,
        "transfer P_L/s+sP_T/(s²+c²|k|²) in every direction",
        "minimum real center dimension",
        "six",
        "one direction only",
    )
    yield (
        "tenreads",
        "nine",
        MOMENT,
        AXES + ", sufficient hidden width",
        "remaining second moments",
        "three overlaps forming a positive semidefinite correlation matrix",
        "arbitrary independent overlaps in [−1,1]",
    )
    yield (
        "tenreads",
        "ten",
        MOMENT,
        AXES + ", d=m(ones,ones)=0",
        "leading observed impulse",
        "P_L+cos(|k|t)P_T, unique despite one extra scalar equation",
        "unknown input and read pairing",
    )
    yield (
        "tenreads",
        "error",
        MOMENT,
        AXES + ", d=m(ones,ones)≤η",
        "second moment error relative to squared cross product",
        "at most η|k|²|x|²/4",
        "independent errors on axis tests",
    )
    yield (
        "tenreads",
        "split",
        "designed six-dimensional ordered x,y,z exponential product",
        "unit curl matrices, small k along a fixed direction",
        "signed principal angle split",
        "k₁k₂k₃/|k| + O(|k|⁴)",
        "all finite-tap architectures",
    )


def verify():
    docs = {
        key: pinned(ROOT / "work/geodesic_correspondence" / key / "audit.json", h)
        for key, h in PINS.items()
    }
    verify_direction(docs)
    for n, a, b in docs["poleflight"]["normalized_step"]:
        exponent = log1p(-1 / n**2)
        require(
            abs(a + expm1(n * exponent)) < 1e-12
            and abs(b + expm1(n * n * exponent)) < 1e-12
            and a <= 1 / n,
            "step calibration",
        )
    response = docs["fluxpair"]
    # Variables a_L,a_T,b_L,b_T. Each omission changes b_T.
    rows = ((1, -1, 1, -1), (1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0))
    require(
        response["rank"] == list(range(5)) and response["realization"] == 6, "pole rank"
    )
    for j, v in enumerate(response["omit_direction"]):
        require(
            v[3] != 0
            and [
                i
                for i, w in enumerate(rows)
                if sum(a * b for a, b in zip(v, w, strict=True))
            ]
            == [j],
            "residue independence",
        )
    ten = docs["tenreads"]
    require(
        ten["pins"] == {k + "/audit.json": PINS[k] for k in ("poleflight", "fluxpair")},
        "linear dependencies",
    )
    require(
        [
            ten[k]
            for k in (
                "overlap_dimension",
                "diagonal_jacobian_rank",
                "after_psd",
                "independent_control",
                "tensor_rank",
            )
        ]
        == [3, 1, 0, 6, 27],
        "positive cone intersection",
    )
    # Check the moment discrepancy on a rational Gram grid including negative overlaps.
    for a, b, c in product(range(-2, 3), repeat=3):
        if 8 + 2 * a * b * c - 2 * (a * a + b * b + c * c) < 0:
            continue
        d = 6 - a - b - c
        for x, y, z in product((-2, -1, 0, 1, 2), repeat=3):
            error = (2 - a) * x * y + (2 - b) * x * z + (2 - c) * y * z
            require(
                4 * abs(error) <= d * (abs(x) + abs(y) + abs(z)) ** 2,
                "second moment price",
            )
    # Independent trace of Rx Ry Rz, with signs reversed for the second branch.
    for k, angles in zip(
        ((0.2, 0.3, 0.4), (0.2, -0.3, 0.4), (0.2, 0.3, 0)),
        ten["ordered_angles"],
        strict=True,
    ):
        x, y, z = k
        base = cos(x) * cos(y) + cos(x) * cos(z) + cos(y) * cos(z)
        for sign, value in zip((1, -1), angles, strict=True):
            trace = base - sign * sin(x) * sin(y) * sin(z)
            require(abs(acos((trace - 1) / 2) - value) < 1e-12, "ordered split")
    return docs


def check_crossings(doc):
    # Rational alternating-series bounds keep the near-sonic crossing resolved.
    def sine_bounds(x):
        term = total = x
        for j in range(1, 19):
            term = -term * x * x / ((2 * j) * (2 * j + 1))
            total += term
        return total - term * x * x / (38 * 39), total

    roots = doc["axis_root_e10"]
    require(
        len(roots) == 6
        and doc["moving_polynomial_degree"] == 6
        and doc["strip_strict"] == 2,
        "resonance controls",
    )
    for key, (lo, hi) in roots.items():
        alpha = Fraction(key)
        require(
            0 < alpha < Fraction(1, 2) and 0 < lo < hi < 62831853072, "slow crossing"
        )
        for i, t in enumerate((lo, hi)):
            x = Fraction(t, 2 * 10**10)
            difference = sine_bounds(x)[i] - 2 * sine_bounds(alpha * x)[1 - i]
            require((-1) ** i * difference > 0, "crossing sign")
    require(
        Fraction(doc["sonic_quartic"]) == (Fraction(1, 16) - Fraction(1, 4)) / 24,
        "sonic sign",
    )


def verify_flux(docs, traces):
    check_crossings(docs["mobileflux"])
    stock = docs["fluxstock"]
    charge = traces["wedge_charge.json"]
    transfer = traces["wedge_transfer.json"]
    require(
        charge["sha"]
        == transfer["sha"]
        == traces["allways_wedge.json"]["sha"]
        == stock["graph"],
        "shared graph",
    )
    # Sum the rational part of the Fourier price in Q(sqrt(5)).
    # 4 cos(k) = a + b sqrt(5). The conjugate grid cancels the irrational part.
    grid = [(4, 0), (-1, 1), (-1, -1), (-1, -1), (-1, 1)]
    price = Fraction(0)
    for (a, b), (c, d), (e, f) in product(grid, repeat=3):
        if a == 4:
            continue
        x, y = 4 + a + c + e, b + d + f
        m, n = 16 - a * a - 5 * b * b, -2 * a * b
        p, q = 256 - x * x - 5 * y * y, -2 * x * y
        price += Fraction(16 * (m * p - 5 * n * q), 125 * (p * p - 5 * q * q))
    runs = charge["runs"]
    require(
        price == Fraction(stock["price"])
        and abs(float(price) - runs["minimum"][0]["norm"] ** 2) < 1e-12,
        "periodic price",
    )
    require(
        abs(runs["string"][0]["norm"] ** 2 - 8) < 1e-12
        and charge["L"] == 2
        and charge["shape"] == [5] * 3,
        "string",
    )
    require(
        all(
            r["q_error"] < 1e-12
            for k, rows in runs.items()
            if k != "mean_edit"
            for r in rows
        )
        and runs["mean_edit"][1]["q_error"] > 2e-4
        and max(r["change"] for r in runs["minimum"]) < 1e-11,
        "charge controls",
    )
    require(
        transfer["complex_entries"] == stock["entries"] == 14625
        and max(r["maximum"] for r in transfer["rows"]) < 2e-13
        and transfer["retained_error"] < 6e-14,
        "all-mode transfer",
    )
    reader = docs["fluxread"]
    require(
        reader["ranks"] == [[1, 2, 3, 11, 7], [1, 2, 1, 7, 7], [1, 2, 2, 9, 7]]
        and reader["hidden_dc_squared"] == 96,
        "visible and hidden modes",
    )


def verify_filter(doc, traces):
    require(
        doc["squares"] == 24
        and doc["ranks"] == [11, 12]
        and doc["free_dimensions"] == [5, 4],
        "Laurent faces",
    )
    modes = traces["shifted_filter.json"]["rows"]
    edge = traces["shifted_edge.json"]["rows"]
    require(
        len(modes) == doc["modal_points"] == 11 and doc["sample_period"] == 3,
        "filtered panel",
    )
    reads = 0
    for row, transient in zip(modes, edge, strict=True):
        k = row["k"]
        require(
            k == transient["k"]
            and row["defect"] < 6e-12
            and transient["error"] < 2e-14,
            "exact edge",
        )
        f = (1 + sum(map(cos, k))) / 4
        for i, measured in enumerate(row["shifted"]):
            rest = sum(cos(k[j]) for j in range(3) if j != i)
            expected = (1 - cos(k[i])) * (4 + rest) / (8 * (1 + f))
            require(abs(expected - measured) < 1e-13, "shifted fraction")
        amp = (3 + f) * sum(sin(x) ** 2 for x in k) ** 0.5 / (16 * (1 + f))
        v, w = 1, f
        require(len(transient["visible"]) == 10, "transient length")
        for value in transient["visible"]:
            require(abs(value - amp * abs(v)) < 1e-13, "isolated shifted read")
            v, w = w, 2 * f * w - v
            reads += 1
    require(reads == doc["transient_reads"] == 110, "read count")


def verify_readpole(doc):
    from itertools import combinations

    from .allways import VEL

    # Work in quarter units. Columns ending at a rest span the three axes.
    cols = []
    for i, j in combinations(range(8), 2):
        moment = tuple(b - a for a, b in zip(VEL[i], VEL[j], strict=True))
        port = tuple(
            int(j == 2 * h)
            - int(j == 2 * h + 1)
            - int(i == 2 * h)
            + int(i == 2 * h + 1)
            for h in range(3)
        )
        require(moment == port, "first moment")
        cols.append(moment)
    require(
        len(cols) == doc["pair_columns"] == 28
        and 3 * len(cols) == doc["physical_row_checks"]
        and doc["gradient_rank"] == 3
        and all(tuple(int(i == j) for j in range(3)) in cols for i in range(3)),
        "read columns",
    )
    half = Fraction(1, 2)
    require(
        (half - 1) * (half**2 + 1) == Fraction(doc["unseen_residual"])
        and doc["dc_multiplier"] == 8
        and doc["shell_floor_pi_units"] == 4,
        "hidden residual and calibration",
    )
    weights = (Fraction(1, 9), Fraction(1, 4), Fraction(4, 9))
    require(
        [[int(x > y) - int(x < y) for y in weights] for x in weights]
        == doc["controls"],
        "anisotropic crossings",
    )


def verify_turnweight(a):
    for path, digest in a["pins"].items():
        name = path.split("/")[1]
        if path.startswith("engine/"):
            base = ROOT / (
                "work/geodesic_lab/natural"
                if name.endswith(".json")
                else "tools/atlas_tools/geodesic/encounter_studies"
            )
            require(
                sha256((base / name).read_bytes()).hexdigest() == digest,
                "turn weight input",
            )
        else:
            require(PINS[path.split("/")[0]] == digest, "turn theory input")
    m = list(map(Fraction, a["returns"]))
    require(
        m == [1, 0, 0, Fraction(121, 256)]
        and 2 * (m[0] - m[3]) == Fraction(a["tangent_norm2"]) == Fraction(135, 128),
        "equal norm tangent",
    )
    require(
        a["ranks"] == [[2, 2, 2], [2, 2, 2], [3, 3, 4], [3, 3, 4]] * 4
        and a["gram_residual"] < 3.8e-14,
        "two layout moving ranks",
    )
    require(
        all(change > 0 and slope < 0 for _, _, change, slope in a["gradient_rows"]),
        "temporal gradient contrast",
    )


def verify_bulkflux(a):
    require(
        a["pins"] == {k + "/audit.json": PINS[k] for k in ("bulkprice", "freearrows")},
        "bulk flux inputs",
    )
    upper = Fraction(77725, 255552) * Fraction(6, 7) ** 4
    require(
        upper == Fraction(a["cycle_bound"])
        and 1 / (1 + upper) == Fraction(a["moving_floor"]) > Fraction(".85898"),
        "moving fraction",
    )
    rows = a["shift"]
    require(
        len(rows) == 30
        and {r[0] for r in rows} == {8, 16, 32, 64, 128}
        and {Fraction(r[4]) > 0 for r in rows} == {False, True},
        "signed shift controls",
    )
    for width, n, both, e, _, w in rows:
        require(
            0 < Fraction(e) < Fraction(4, width**2)
            and abs(Fraction(w)) < Fraction(5, width),
            "shift scales",
        )
        if not n and not both:
            require(
                width * Fraction(w) == -1 - Fraction(e) / 2, "weighted shift launch"
            )


def verify_bulkprice(a):
    require(
        a["pins"]
        == {
            k + "/audit.json": PINS[k]
            for k in ("birthprice", "coldprice", "waveprice", "cubeprice", "freearrows")
        },
        "bulk inputs",
    )
    diagonal = []
    for h in (Fraction(".97673"), Fraction(".97674")):
        diagonal.extend([-Fraction(".12") / h] * 6)
        diagonal.append(-(h - Fraction(".72")) / h)
    require(
        diagonal == list(map(Fraction, a["p_multipliers"])), "joint transfer diagonal"
    )
    require(
        a["axes"] == [3, 6, 9]
        and a["one_axis"] == [3, 5, 7]
        and a["metric_det"] == "beta**3"
        and a["moments"] == [4] * 3
        and a["envelopes"] == 2,
        "bulk spans and packet controls",
    )


def verify_birthprice(docs):
    a, b = docs["birthprice"], docs["coldprice"]
    pins = a["pins"]
    panel = pinned(
        ROOT / "work/geodesic_lab/natural/cube_start.json",
        pins["engine/cube_start.json"],
    )
    require(
        sha256(
            (
                ROOT / "tools/atlas_tools/geodesic/encounter_studies/cube_start.py"
            ).read_bytes()
        ).hexdigest()
        == pins["engine/cube_start.py"],
        "cube launch code",
    )
    require(
        panel["audit"]["passed"] and len(a["rows"]) == 6 and a["clip"] == 3,
        "startup panel",
    )
    for row, native in zip(a["rows"], panel["runs"], strict=True):
        d = Fraction(row["delta"])
        require(
            float(d) == native["change"]
            and row["error"] < 3.4e-17
            and native["history"][10]["selected"] == 0,
            "startup agreement",
        )
        if d:
            require(
                native["max_control_gap"][1:] == [0] * 4
                and all(d * x < 0 for x in native["amplitude_change"]),
                "compensated edit",
            )
    require(
        b["pins"]
        == {
            k + "/audit.json": PINS[k]
            for k in ("birthprice", "assemblyflow", "coldcontact")
        },
        "conditional price inputs",
    )
    f = Fraction
    u = f(6, 55) + f(1, 2**20)
    seed = u * u * f(a["mean_lower"]) / 4
    require(
        seed == f(b["seed_lower"]) > f("1.24e-9") and f(b["hop"]) == u**10 / 32,
        "ideal mean transfer",
    )
    for r, v in b["bounds"]:
        require(
            f(v) == (1 - u) * seed * f(b["hop"]) ** (r + 4) > 0,
            "ideal nonidentity witness",
        )
    require(
        f(b["exterior_failure"]) == f(docs["coldcontact"]["loss"]) < f(".000122")
        and f(b["late"]) < f("2.5e-7"),
        "exterior conditional guards",
    )


def verify_cubeprice(docs):
    a, b = docs["cubeprice"], docs["waveprice"]
    require(
        a["terms"] == 24 and b["pins"] == {"cubeprice/audit.json": PINS["cubeprice"]},
        "cube pins",
    )
    for n, row in enumerate(a["cones"], 1):
        slopes = list(map(Fraction, row["slopes"]))
        require(
            row["n"] == n
            and row["side"] == 2 * n + 4
            and len(slopes) == n + 2
            and slopes[n] > 0
            and float(sum(slopes)) == row["partial"]
            and all(
                0 <= v <= 10 * Fraction(".45") ** (10 * i) for i, v in enumerate(slopes)
            ),
            "restored section scale including 220 per tick",
        )
    require(
        len(a["cones"]) == 3
        and b["ranks"] == [[n, 2 * n**3 - 1 - int(n % 2 == 0)] for n in (5, 6, 9, 12)],
        "cube rank",
    )
    require(
        b["cross"]
        == [
            [
                [
                    0 if len({i, j, k}) < 3 else (1 if j == (i + 1) % 3 else -1)
                    for k in range(3)
                ]
                for j in range(3)
            ]
            for i in range(3)
        ],
        "negative cross product",
    )


def verify_assemblyflow(docs):
    a = docs["assemblyflow"]
    cold = docs["coldcontact"]
    require(
        a["pins"]
        == {k + "/audit.json": PINS[k] for k in ("coldcontact", "pricedflow")},
        "assembly inputs",
    )
    f = Fraction
    mass = 7 * f(cold["leader_floor"]) ** 2
    error = f("3e-7") / f(".008")
    upper = 1 + error
    mix = 0
    for i, (row, count) in enumerate(
        zip(a["cases"], (2, 62, 152, 296), strict=True), 1
    ):
        deficit = 2 * (1 - f(row["leader"]) / f(".976730300001"))
        require(
            row["tick"] == 10 * i
            and deficit == f(row["twice_deficit"]) < f(row["tol"]),
            "winner error",
        )
        if i > 1:
            mass *= (1 - 56 * f(row["gap"])) ** count
        else:
            require(f(row["gap"]) == f(".02"), "two arrival sites")
        mix += f(row["tol"])
        error += f(".009") * upper
        upper *= f("1.009")
    require(
        mass - f(cold["loss"]) >= f(a["price_probability"]) > f(".092"), "joint prior"
    )
    lo, hi = map(f, a["common"])
    error += f(".00025") * f(a["max_ratio"])
    require(
        f(a["shared"]) == f("1/4")
        and f(a["shared"]) - error > f(a["min_ratio"]) == f(".21")
        and 1 - error - mix > f(a["matched_ratio"]) == f(".95")
        and upper / (1 - f(".00025")) < f(a["max_ratio"]) == f("1.04")
        and f(".008") * f(a["max_ratio"]) < lo < hi < f(".009") * f(a["matched_ratio"])
        and [lo, hi] == [f(".0084"), f(".0085")],
        "common interval endpoints",
    )


def verify_pricedflow(a):
    base = ROOT / "work/geodesic_lab/natural"
    for name, digest in a["pins"].items():
        folder = (
            ROOT / "tools/atlas_tools/geodesic/encounter_studies"
            if name.endswith(".py")
            else base
        )
        require(
            sha256((folder / name.split("/")[1]).read_bytes()).hexdigest() == digest,
            "priced flow pin",
        )
    panel = pinned(base / "priced_flow.json", a["pins"]["engine/priced_flow.json"])
    require(a["graph"] == panel["sha"] and len(a["runs"]) == 4, "paired startup")
    for native, row in zip(panel["runs"], a["runs"], strict=True):
        bright = native["sign"] == 1
        require(
            row["sign"] == native["sign"]
            and row["dense"] == native["dense"]
            and abs(native["drift"] - row["drift"]) < 1e-18
            and -7e-8 < row["drift"] < -5e-8
            and row["wrong_shift"] > 4e-5
            and row["raw_local"] < 9.6e-8
            and row["checks"]["flow"] < 1.1e-20
            and row["checks"]["empty"] < 1.4e-29
            and row["checks"]["endpoint"] == 79
            and (row["truncation"][0] > 1e-12) == bright
            and row["truncation"][-1] < 6.1e-19,
            "endpoint and orientation controls",
        )


def verify_rawprice(a):
    require(
        a["harness"]
        == "013d53078179c3169e5fc9a033aa26b51bd2bd1168b8708630e5640f3aca44e8"
        and a["scale"] == 11,
        "raw arithmetic",
    )
    require(
        a["collision"] == {"degree": 12, "steps": 3, "rank": 12, "distinct_mod": 1},
        "colliding grid",
    )
    rows = a["triangle"]
    require(
        [r["steps"] for r in rows] == [1, 2, 7, 10]
        and Fraction(a["common_floor"]) == Fraction("6.9e-6")
        and all(
            (r["degree"], r["points"], r["rank"]) == (2, 10, 9) and r["floor"] > 6.9e-6
            for r in rows
        ),
        "triangle prices",
    )
    c, t = Fraction(16, 11), Fraction(1, 2**20)

    def q(x):
        return 8 * x * x + (c - 8 + 8 * t) * x + c * t

    def step(x):
        return 8 * x / (c + 8 * x) - t

    require(a["steps"] == 16 and len(set(a["ratio"])) == 3, "rational controls")
    for (x, y), value in zip(
        [
            (Fraction(3, 5), Fraction(2, 3)),
            (Fraction(3, 5), Fraction(4, 5)),
            (Fraction(2, 3), Fraction(2, 3)),
        ],
        a["ratio"],
        strict=True,
    ):
        for _ in range(17):
            require(
                (x - y) ** 2 == Fraction(value) * q(x) * q(y) and q(x) * q(y) != 0,
                "rational countercontrol",
            )
            x, y = step(x), step(y)


def verify_drivenprice(docs):
    a = docs["drivenprice"]
    require(
        a["pins"]
        == {**docs["recordcost"]["pins"], "recordcost/audit.json": PINS["recordcost"]},
        "driven triangle dependencies",
    )
    c, tau = Fraction(16, 11), Fraction(1, 2**20)
    rate, weight = Fraction(a["high_rate"]), Fraction(a["dual_weight"])
    m = c + Fraction(".32")
    require(
        a["high_steps"] == 53
        and max(c / m**2, 1 / (2 * c)) + 2 * weight / m < rate < 1
        and c / m**2 < weight * rate,
        "high contraction",
    )
    fast, slow = map(Fraction, a["low_rates"])
    x = u = Fraction("1.455")  # pre-clip bounds in units of tau
    for _ in range(3):
        x, u = max(0, (x + 2 * u + Fraction(".1")) / c - 1), max(0, x / c - 1)
    require(
        x == u == 0
        and a["small_drive"] == ".1 tau"
        and a["seven_tick"]
        and fast**4 * slow**3 > 1
        and fast**7 * slow**3 > Fraction("2.8"),
        "clipped u and sparse drives",
    )
    n, k = a["horizon"], a["split"]
    spread = Fraction(a["spread"])
    require(
        (n, k) == (4096, 303)
        and 2 * (n + k + 1) == a["balance_multiplier"] == 8800
        and 3 * rate ** (n - k - 53) + 12 * tau / Fraction("2.8") ** 30
        < spread
        == Fraction("1e-12")
        and (Fraction(".12") ** 2 - spread) / 8800
        > Fraction(a["quadratic_obstruction"])
        == Fraction("1.63e-6"),
        "three receiver groups",
    )


def verify_recordcost(docs):
    a = docs["recordcost"]
    for k in ("coldtriad", "coldcontact"):
        require(a["pins"][k + "/audit.json"] == PINS[k], "record cost dependencies")
    require(
        a["pins"]["engine/triad_chain.py"]
        == docs["coldcontact"]["pins"]["engine/triad_chain.py"],
        "one-way wiring",
    )
    b = list(map(Fraction, a["cancel"]))
    require(
        len(b) == 3 and all(2 * v - sum(b) + int(i == 0) == 0 for i, v in enumerate(b)),
        "blank preimage per unit drive",
    )
    require(
        a["steps"] == docs["coldcontact"]["deadline"] == 59
        and a["record_floor"] == docs["coldtriad"]["x"]
        and Fraction(a["record_floor"]) ** 2 / (2 * a["steps"])
        == Fraction(a["per_step"])
        > Fraction(".000122"),
        "paired error bound",
    )


def verify_coldcontact(docs):
    a = docs["coldcontact"]
    files = {}
    for name, h in a["pins"].items():
        f = name.removeprefix("engine/")
        if f.endswith(".py"):
            path = ROOT / "tools/atlas_tools/geodesic/encounter_studies" / f
            require(
                sha256(path.read_bytes()).hexdigest() == h, "competition panel source"
            )
        else:
            files[f] = pinned(ROOT / "work/geodesic_lab/natural" / f, h)
    early, late = files["cold_contest.json"], files["cold_delayed.json"]
    require(
        early["sha"] == late["sha"]
        and late["initial_panel"] == a["pins"]["engine/cold_contest.json"]
        and len(early["cases"]) == 9
        and len(late["cases"]) == 8,
        "paired native panels",
    )
    for i, (x, y) in enumerate(zip(early["cases"][:8], late["cases"], strict=True)):
        require(
            x["seed"] == y["seed"] == 99810 + i and x["sha256"] == y["sha256"],
            "identical contenders",
        )
        for case in (x, y):
            bright, dark, blank = case["runs"]
            require(
                not dark["hits"]
                and not blank["hits"]
                and (bright["history"][60]["xyz"][0] > 0.12)
                == (case is y and i in (2, 3, 4)),
                "matched controls",
            )
    first = early["cases"][3]["runs"][0]["history"]
    require(
        first[5]["h"] > 0
        and first[6]["xyz"][0] == 0
        and early["cases"][8]["conditional"],
        "gate without ignition and separate control",
    )
    # Rotation at quiet h still loads both input means through the four products.
    U, tau = Fraction(6, 55), Fraction(1, 2**20)
    copy = Fraction(".115")
    delta = copy**3 * Fraction(".046")
    rot = (1 + 2 * U) * (U + tau) / (1 - (1 + 2 * U) * delta)
    require(
        (U + tau) / Fraction(".954") < copy
        and rot < Fraction(".135")
        and (U + tau) / (1 - delta) < Fraction(".11")
        and copy**3 * Fraction(".11") * Fraction(".245")
        < Fraction(".24") * Fraction(".12") ** 4,
        "quiet rotation mean allowance",
    )
    loss = 42 * 8 * 20 * Fraction(21**3, 2**39) / (1 - Fraction(27, 21) ** 3 / 32)
    require(
        loss == Fraction(a["loss"])
        and Fraction(a["leader_floor"]) - loss > Fraction(".123"),
        "infinite cone probability",
    )
    E = Fraction("3e-7")
    for _ in range(4):
        E = 4 * E + Fraction("5e-7")
    sigma = Fraction("2e-10") / (1 - Fraction(".06") ** 5)
    total = Fraction("2e-7") * Fraction(11, 9) + Fraction("1.24") * sigma
    require(
        E == Fraction(a["E48"]) and E + 10 * total < Fraction(".00013"),
        "dark tail margin",
    )
    h = Fraction(a["H13"])
    require(
        h / (Fraction(16, 11) + h) > 7 * tau
        and 14 + docs["coldtriad"]["slow"][0] + 1 == a["deadline"],
        "bright deadline",
    )


def verify_cold(docs):
    a = docs["coldtriad"]
    files = {}
    for name, h in a["pins"].items():
        f = name.removeprefix("engine/")
        if f.endswith(".py"):
            path = ROOT / "tools/atlas_tools/geodesic/encounter_studies" / f
            require(sha256(path.read_bytes()).hexdigest() == h, "cold source")
        else:
            files[f] = pinned(ROOT / "work/geodesic_lab/natural" / f, h)
    require(len({v["sha"] for v in files.values()}) == 1, "unchanged native wire")
    one = files["coldtriad.json"]["runs"]
    two = files["cold_layout.json"]["runs"]
    singles = [r for r in one if sum(map(abs, r["signs"])) == 1]
    require(
        len(one) == 17 and len(two) == 9 and len(singles) == 8, "cold comparison roster"
    )
    for r in singles:
        last = max(v["n"] for v in r["history"] if v["r"] != 0)
        require(
            r["history"][5]["h"] > 0 and last == (16 if r["eps"] == 0.008 else 46),
            "single fires before silence",
        )
    for r in one + two:
        s, t = r["signs"]
        if s * t > 0:
            require(r["history"][42]["r"] > 0.2, "native bright")
        if s + t == 0:
            require(
                not r["hits"] and all(v["r"] == 0 for v in r["history"]), "native dark"
            )
    c, tau = Fraction(16, 11), Fraction(1, 2**20)
    require(
        Fraction(".2") / (c + Fraction(".2")) - tau > Fraction(a["x"])
        and (Fraction(".0022") + Fraction(".001")) / c == Fraction(".0022"),
        "raw read and no-self diameter",
    )
    for key, start, load, shrink, deadline, goal in (
        ("slow", 6, 2, 2, 51, ".2"),
        ("fast", 10, 2, 2, 45, ".2"),
        ("noself", 10, 1, 3, 49, ".4"),
    ):
        r = start * tau
        for _ in range(a[key][0]):
            r = Fraction(
                ((2 * r / (c + load * r) - shrink * tau) * 2**100) // 1, 2**100
            )
        require(
            r == Fraction(a[key][1]) > Fraction(goal)
            and a["seed_tick"] + a[key][0] + int(key != "noself") == deadline,
            "cold comparison time",
        )


def verify_wait(docs):
    a = docs["pulsewait"]
    src = ROOT / "tools/atlas_tools/geodesic/encounter_studies/triad_chain.py"
    require(
        sha256(src.read_bytes()).hexdigest() == a["pins"]["engine/triad_chain.py"],
        "pulse source",
    )
    d = pinned(
        ROOT / "work/geodesic_lab/natural/triad_chain.json",
        a["pins"]["engine/triad_chain.json"],
    )
    require(
        d["species"] == 881 and d["audit"]["passed"] and len(d["runs"]) == 8,
        "autonomous pulse",
    )
    for r in d["runs"]:
        bright = r["arms"][0] == r["arms"][1]
        require(
            r["sign"] == r["arms"][0]
            and len(r["trajectory"]) == 18
            and r["error"] < 6e-17
            and [h[:5] for h in r["hits"]] == ([[15, 0, 0, 0, 0]] if bright else []),
            "warm receiver comparison",
        )
    # Positive binomial partial sum bounds the worst-case growth from below.
    term = total = Fraction(1)
    for j in range(1, 61):
        term *= Fraction(a["ratio_rate"]) * (a["deadline"] - 15 - j) / j
        total += term
    require(
        total * Fraction(".425") * Fraction(a["Hmin"])
        > Fraction(".45") * Fraction(".62")
        and Fraction(".45") * (3 * Fraction(".48") - Fraction(".01")) / 4
        > Fraction(a["permanent"]),
        "analytical decision deadline",
    )


def verify_triad(docs):
    d = docs["readytriad"]
    src = ROOT / "tools/atlas_tools/geodesic/encounter_studies/triangle_wake.py"
    require(
        sha256(src.read_bytes()).hexdigest() == d["pins"]["engine/triangle_wake.py"],
        "triangle replay source",
    )
    trial = pinned(
        ROOT / "work/geodesic_lab/natural/triangle_wake.json",
        d["pins"]["engine/triangle_wake.json"],
    )
    require(
        trial["audit"]["passed"]
        and trial["audit"]["track"] == "canonical"
        and len(trial["runs"]) == 48,
        "triangle interface",
    )
    tiny = 0
    for r in trial["runs"]:
        samples = {s["n"]: s for s in r["samples"]}
        h = Fraction(str(r["H"]))
        if h:
            delta = Fraction(samples[16]["lower"][0]) - Fraction(
                samples[16]["upper"][1]
            )
            require(delta > Fraction(".425") * h, "positive signed split")
            if h == Fraction("1e-25") and samples[64]["native_diff"] == 0:
                tiny += 1
    require(tiny == d["unresolved_at_64"] == 12, "preserve binary64 ties")
    c, tau = Fraction(16, 11), Fraction(1, 2**20)
    m, M, u, v = map(Fraction, (".54544520", ".54544525", ".272722917", ".27272295"))
    lo, hi = map(Fraction, d["growth"])
    require(
        -tau < m - 2 * v < M - 2 * u < 0 and 1 < lo < 2 / (c + M) < 2 / (c + m) < hi,
        "inner sum and active growth",
    )
    a, b = map(Fraction, d["latch"])
    require(
        a < 2 * a / (c + 2 * a) - tau < 2 * b / (c + 2 * b) - tau < b
        and 2 * c < (c + 2 * a) ** 2,
        "opposite pair contraction",
    )
    require(min(d["path_e10"][:5]) > 10**9, "attached path recruitment")


def verify_passive(docs):
    a = docs["passiveport"]
    records = {}
    for path, digest in a["pins"].items():
        prefix, name = path.split("/")
        if prefix != "engine":
            require(PINS[prefix] == digest, "passive dependencies")
        elif name.endswith(".py"):
            src = ROOT / "tools/atlas_tools/geodesic/encounter_studies" / name
            require(sha256(src.read_bytes()).hexdigest() == digest, "passive checker")
        else:
            records[name] = pinned(ROOT / "work/geodesic_lab/natural" / name, digest)
    q = records["quiet_cov.json"]
    K = q["exact"]
    require(
        K[3][4] == a["lag3"] == "-1/32"
        and K[6][4:7:2] == a["lag6"]
        and a["entries"] == 448,
        "port moments",
    )
    short = q["cases"][-1]
    require(
        short["n"] == 64
        and short["empty"]
        and short["cross0_sd"] > 0.17
        and short["draw_lag0"][0][1] > 0.07
        and q["cases"][-2]["draw_lag0"][0][1] < 0,
        "short record misses",
    )
    runs = records["port_order.json"]["runs"]
    require(
        len(runs) == 12
        and sum(bool(r["C_fires"]) for r in runs) == 6
        and max(r["error"] for r in runs) < 1.4e-16,
        "native last section only",
    )
    for r in runs:
        require(
            r["C_fires"]
            == ([[55, 0], [55, 2]] if r["signs"][0] != r["signs"][1] else []),
            "first distant fires",
        )
    # Worst endpoints. Allow twice the learned entry error and all prior turns.
    for m in range(1, 7):
        for i, sign in product(range(4), (-1, 1)):
            k = abs(Fraction(K[m][4 + i]) + sign * Fraction(K[m][4 + (i + 2) % 4]))
            loss = max(m - 2, 0) * Fraction(".000854") * Fraction(".0099")
            error = 4 * Fraction(a["tolerance"])
            if m == 6 and i % 2 == 0 and sign == -1:
                require(
                    (k - error) * Fraction(".006") - loss
                    > Fraction(".00033076") + Fraction(".0000397"),
                    "fire reserve",
                )
            else:
                require(
                    (k + error) * Fraction(".007") + loss
                    < Fraction(".00033075") - Fraction(".0000111"),
                    "miss reserve",
                )


def verify_loopratio(docs):
    a = docs["loopratio"]
    require(
        all(PINS[path.split("/")[0]] == h for path, h in a["pins"].items()),
        "loop ratio dependencies",
    )
    require(
        a["corrections"]
        == [["0", "2", "0"], ["1/5", "-12/13", "14/13"], ["0", "-4", "0"]]
        and a["log_rank"] == [4, 5]
        and a["sign_cases"] == 32,
        "local deposit correction and gain controls",
    )
    lo, hi = (Fraction(x, 10**16) for x in docs["freearrows"]["T_e16"])
    err = Fraction(101, 99)
    lower, upper = (Fraction(x, a["scale"]) for x in a["error_box"])
    require(
        a["error_box"] == [13170192, 13751219] and a["scale"] == 10**9,
        "ratio reading interval",
    )
    matches = []
    rows = docs["loopfield"]["scaled_1e10"]
    for axis, n, rev, bounds, _ in rows:
        v, w = sorted(Fraction(abs(x), 10**10) for x in bounds)
        left, right = v / hi / err, w / lo * err
        if n == 4:
            require(
                w / lo < Fraction(a["tail_upper"]) < lower / err,
                "both orientations bound the tail",
            )
        if left <= upper and right >= lower:
            require(
                lower <= left <= right <= upper,
                "full uncertainty inside reported interval",
            )
            matches.append((axis, n, rev))
    require(
        len(rows) == a["layouts"] == 14 and matches == [("z", 2, False)],
        "axis and circulation discrimination",
    )


def verify_contactline(docs):
    d = docs["contactline"]
    harness = (
        ROOT
        / "work/relational_physics/sources/relic/docs/working/geodesic_campaign/harness/arche_engine.py"
    )
    require(
        sha256(harness.read_bytes()).hexdigest() == d["harness"] and d["bits"] == 290,
        "line interface harness",
    )
    rows = d["cases"]
    require(
        len(rows) == 11
        and [r.get("triple", r.get("dark")) for r in rows]
        == [424, 386, 424, 106, 424, 387, 358, 376, 396, 406, 414]
        and rows[1]["level_e8"] > 12045000
        and rows[2]["delay"] == 106
        and rows[3]["cut"]
        and rows[5]["both"]
        and rows[-1]["power"] == 33,
        "pulse, wrong parity, return cut, double seed and strength sweep",
    )
    c, tau = Fraction(16, 11), Fraction(1, 2**20)
    lo, hi = map(Fraction, d["exponent"])
    lower = (lo * (c + 30 * tau) ** 2 / c) ** 2 - 2
    upper = (hi * c) ** 2 - 2
    require(
        0 < lower < upper and lower**2 < 2 < upper**2, "seven-site spectral bracket"
    )
    gain = Fraction(7, 4) * c / ((c + 30 * tau) * (c + 30 * tau + Fraction(".27")))
    require(
        gain == Fraction(d["min_factor"]) > Fraction("1.014")
        and d["propagate7_lower_e8"] > 10078000,
        "outward recruitment",
    )


def verify_capacity(docs):
    a = docs["readcapacity"]
    require(
        all(PINS[path.split("/")[0]] == h for path, h in a["pins"].items()),
        "repeated probe dependencies",
    )
    stock = Fraction(a["max_incident_stock"])
    drift = Fraction(a["max_drift"])
    gap = Fraction(a["gap_per_b"])
    dark = Fraction(a["dark_current_change_less"])
    require(
        stock
        == docs["detector"]["probe_price"] ** 2 * Fraction(a["max_b2"])
        == Fraction("4.624e-19")
        and Fraction("253.829") * stock < drift < Fraction("2.735") * dark,
        "total probe budget independent of count",
    )
    lo, hi = map(Fraction, docs["detector"]["response_interval"])
    require(
        hi * dark / 256 < gap / 16
        and lo * Fraction(docs["detector"]["current_drop_lower"]) / 256 > gap
        and gap * Fraction(a["margin_fraction"]) * Fraction("1e-11")
        == Fraction("6.25e-31"),
        "one threshold above earlier dark drift",
    )
    require(
        Fraction(a["bilateral_g_squared_over_N_squared"])
        == 4 * 1940 / Fraction(".580") ** 2,
        "absorbed port observation bound, separate from remote constant",
    )


def verify_order(docs):
    a = docs["orderrecord"]
    require(
        all(PINS[path.split("/")[0]] == h for path, h in a["pins"].items()),
        "two-plane dependencies",
    )
    bounds = {
        name: tuple(Fraction(v, a["scale"]) for v in ends)
        for name, ends in a["bounds"].items()
    }
    for key, lo, hi in (
        ("d", "2.05e-6", "2.13e-6"),
        ("x", "2.52e-9", "2.63e-9"),
        ("w", "2.65e-15", "2.76e-15"),
        ("half_y", "1.21e-16", "1.26e-16"),
        ("B", "8.23e-6", "8.52e-6"),
        ("C", "1.34e-23", "1.45e-23"),
    ):
        low, high = bounds[key]
        require(Fraction(lo) < low <= high < Fraction(hi), "scaled order margin " + key)
    # Interior arithmetic check at one scale, without inferring pulse isolation.
    T = Fraction(sum(docs["freearrows"]["T_e16"]), 2 * 10**16)
    axial = next(
        r[3] for r in docs["loopfield"]["scaled_1e10"] if r[:3] == ["z", 2, False]
    )
    t = Fraction(sum(axial), 2 * 10**10)
    b = T / (4 * (T * T - t * t))
    ell = b * t / T
    k = b / (1 - b)
    delta = Fraction(a["delta_max"]) / 10

    def turn(A, u):
        inc, p = A - u, k * A + u
        h = max(0, inc**2 - 1) / 2**20
        y = h / (2 + 4 * h)
        return 2 * y * (inc + p - y * (p - inc)) / (1 + y * y)

    d = turn(1 - delta, -2 * delta)
    x = ell * d
    w = turn(1 - x / 2, -x)
    y = b * w
    require(
        0 < y < x and 1 - x + y / 2 - (-x + y) < 1 < 1 - x + y / 2 + x,
        "late-only crossing",
    )
    for key, v in (
        ("d", d),
        ("x", x),
        ("w", w),
        ("half_y", y / 2),
        ("B", d * (4 * delta - b * d) / delta),
        ("C", w * (2 * x - y) / delta),
    ):
        lo, hi = bounds[key]
        require(lo * delta < v < hi * delta, "two-square interior check " + key)


def verify_detector(docs):
    q = docs["electricquotient"]
    require(
        (q["dc"], q["visible"], q["hidden"]) == (6, 13, 15)
        and all(
            row["dims"] == ([6] * 3 if not any(row["k"]) else [6, 12, 13])
            for row in q["grid"] + q["ray"]
        )
        and [row["numerical_hankel"] for row in q["ray"]] == [13, 12, 12, 12],
        "six electric rows and numerical rank losses",
    )
    m = docs["meanread"]
    for name, digest in m["pins"].items():
        base = (
            "tools/atlas_tools/geodesic/encounter_studies"
            if name.endswith(".py")
            else "work/geodesic_lab/natural"
        )
        require(
            sha256(
                (ROOT / base / name.removeprefix("engine/")).read_bytes()
            ).hexdigest()
            == digest,
            "tagged artifacts including scout",
        )
    require(
        m["samples"] == 12
        and m["blocks"] == 19
        and m["rank"] == 28
        and m["gram"] == [2, 5, 48]
        and m["errors_e14"] == [2, 1, 2],
        "two-copy projection inversion",
    )
    u, tau = Fraction(6, 55), Fraction(1, 2**20)
    g = Fraction(800, 828)
    gains = [1 / (1 + (u + tau) * (g - 1) / 4)]
    for _ in range(2):
        gains.append(1 / (1 + (u + tau) * (gains[-1] - 1)))
    mu = (u + tau) * gains[-1] - tau
    for sign in (-1, 0, 1):
        inc = (
            Fraction(".00033090") * (1 - (1 - g) / 16)
            + sign * Fraction(".0005") * (1 - g) / 8
        )
        for gain in gains:
            inc *= gain
        pre = 16 * inc**2 / (Fraction(16, 11) + 16 * (u**2 + mu**2)) - tau
        require(
            (pre > 0) == (sign == 1) and abs(float(pre) - m["pre"][str(sign)]) < 1e-19,
            "tagged preclip",
        )
    d = docs["detector"]
    require(
        all(PINS[path.split("/")[0]] == h for path, h in d["pins"].items()),
        "detector dependencies",
    )
    arms = pinned(ROOT / "work/geodesic_lab/natural/detector_arms.json", ARMS_PIN)
    require(
        arms["pair"] == [5, 6]
        and arms["runs"][0]["work"] < -5e-14
        and arms["runs"][1]["work"] == 0,
        "reduced open cone only",
    )
    require(
        len(d["g2"]) == 8
        and abs(float(sum(map(Fraction, d["g2"]))) - 0.0016757599628456213) < 1e-18
        and Fraction(d["stock"]) + Fraction(".00011") ** 2 < Fraction(".0025") ** 2
        and d["loss_lower"] == "1.3e-14"
        and d["release_lower"] == "2.3e-17"
        and d["current_drop_lower"] == "4.6e-15",
        "prepared detector budget",
    )
    require(
        d["port_transfer"] == "-1/128"
        and d["probe_price"] == 68
        and d["read_gap"] == ["2.5e-26", "2.5e-30"]
        and Fraction("253.829") * (68 * Fraction("1e-11")) ** 2 < Fraction("1.2e-16"),
        "analytical delayed probe and gentle disturbance",
    )


def verify_magnetic(docs):
    a = docs["magneticsector"]
    require(
        all(PINS[path.split("/")[0]] == h for path, h in a["pins"].items()),
        "magnetic dependencies",
    )
    taps = []
    for i in range(3):
        j, k = (i + 1) % 3, (i + 2) % 3
        for bits in product(range(2), repeat=3):
            p, q = 2 * j + bits[j], 2 * k + bits[k]
            taps.append(
                (
                    bits,
                    min(p, q),
                    max(p, q),
                    Fraction((-1) ** sum(bits) * (1 if p < q else -1), 2),
                )
            )
    require(len(set(taps)) == a["taps"] == 24, "density row")
    for kind in ("square", "reversal"):
        rho = {}
        for site, p, q, w in docs["compactloop"][kind]["z"]:
            for shift, i, j, c in taps:
                if (p, q) == (i, j):
                    x = tuple(v - s for v, s in zip(site, shift, strict=True))
                    rho[x] = rho.get(x, 0) + c * Fraction(w)
        expected = (
            {tuple(x): Fraction(v) for x, v in a["rho"]} if kind == "square" else {}
        )
        require(
            {x: v for x, v in rho.items() if v} == expected and sum(rho.values()) == 0,
            "neutral density",
        )
        first = [sum(x[i] * v for x, v in rho.items()) for i in range(3)]
        require(first == docs["compactloop"][kind]["magnetic"], "unwrapped moment")


def verify_range(docs):
    a = docs["currentrange"]
    require(
        all(PINS[path.split("/")[0]] == h for path, h in a["pins"].items()),
        "range dependencies",
    )
    q = Fraction
    T = q(docs["freearrows"]["T_e16"][0], 10**16)
    rho2 = q(docs["entryangle"]["threshold_sq"])
    budget = docs["turnbudget"]
    cap = q(budget["guard"])
    price = q(".044") * q("1.000163") ** 2 * budget["transfer"] / q(".580") ** 2
    floor = q(a["floor"])
    require(
        price == q(a["price"]) < q("253.829")
        and floor**2 < 4 * T * rho2
        and q(a["prior"]) == q(".0005266"),
        "surplus price",
    )
    upper = q(a["prior"]) + q(".000055") * cap + price * (cap**2 - floor**2)
    require(
        upper == q(a["upper"]) < q(".00180944") and upper**2 < 4 * T * T * rho2,
        "entry exclusion",
    )


def verify_local(docs):
    a = docs["currentlocal"]
    require(all(PINS[k] == v for k, v in a["pins"].items()), "local dependencies")
    for size, ratio in a["collar"]:
        require(
            Fraction(ratio) == Fraction(29 * (12 * size**2 + 16), size**3),
            "kernel collar",
        )
    floors = [
        1 / (2 * Fraction(docs["compactloop"][k]["quiet"]))
        for k in ("square", "reversal")
    ]
    require(
        floors == list(map(Fraction, a["current_floor"]))
        and Fraction(10**16, 2 * docs["freearrows"]["T_e16"][1]) > Fraction(".18279"),
        "port floors",
    )
    counts = {}
    for word in product((-1, 1), repeat=10):
        p = next(i for i in range(1, 11) if word == word[i:] + word[:i])
        counts[str(p)] = counts.get(str(p), 0) + 1
    require(
        counts == a["sign_periods"] and a["phase_rank"] == 10, "ten-stage combinatorics"
    )


def verify_compact(docs):
    import numpy as np

    calc = docs["compactloop"]
    a = docs["compactnative"]
    pins = a["pins"]
    base = ROOT / "work/geodesic_lab/natural"
    script = ROOT / "tools/atlas_tools/geodesic/encounter_studies/contender_compact.py"
    archive = base / "contender_compact.npz"
    r = pinned(base / "contender_compact.json", pins[2])
    require(
        pins[:2] == [PINS["compactloop"], PINS["rawcurrent"]]
        and sha256(script.read_bytes()).hexdigest() == pins[4]
        and sha256(archive.read_bytes()).hexdigest() == pins[3] == r["sha256"]
        and a["wire"] == r["sha"] == docs["rawcurrent"]["wire"],
        "compact sources",
    )
    square = calc["square"]
    pairs = list(combinations(range(8), 2))
    stencil = np.zeros((5, 5, 5, 28))
    for x, i, j, q in square["z"]:
        stencil[(*x, pairs.index((i, j)))] = float(Fraction(q))
    require(
        np.count_nonzero(stencil) == 120
        and np.count_nonzero(stencil.any(-1)) == 20
        and (stencil**2).sum() == 63 / 32
        and square["quiet"] == "95/32"
        and square["magnetic"] == [0, 0, 1]
        and calc["reversal"]["magnetic"] == [0, 0, 0],
        "finite field",
    )
    errors = []
    with np.load(archive) as raw:
        require(
            np.max(abs(stencil - raw["z"])) < 6e-17
            and np.sum(raw["idle"] != raw["extra"]) == a["extra"] == 121,
            "layout contrast",
        )
        for run in r["runs"]:
            j = run["j"]
            prefix = run["layout"] + str(round(1e6 * j))
            for suffix in ("_full", "_next"):
                rails = raw[prefix + suffix][..., 32:88].reshape(5, 5, 5, 28, 2)
                delta = (rails[..., 0] - rails[..., 1]) / 2 - j * stencil
                errors.append(float(abs(delta).max()))
            require(
                run["fires"] == (4 if abs(j) == 0.00072 else 0)
                and run["native_error"] < 1.4e-16,
                "compact activation",
            )
    require(
        errors == a["field"]
        and [i for i, x in enumerate(errors) if x >= 1e-16] == [1, 3, 7, 9]
        and a["misses_e16"] == 4
        and max(errors) < 1.2e-16,
        "compact near misses",
    )


def verify_rawcurrent(docs):
    a = docs["rawcurrent"]
    files = {}
    for name, digest in a["pins"].items():
        if "/" in name:
            require(PINS[name.split("/")[0]] == digest, "raw dependency")
            continue
        path = (
            ROOT / "work/geodesic_lab/natural" / name
            if not name.endswith(".py")
            else ROOT / "tools/atlas_tools/geodesic/encounter_studies" / name
        )
        if name.endswith(".json"):
            files[name] = pinned(path, digest)
        else:
            require(sha256(path.read_bytes()).hexdigest() == digest, "raw source")
    words = files["contender_word.json"]
    fixed = files["contender_fixed.json"]
    require(
        a["wire"] == words["sha"] == fixed["sha"] == docs["contestfield"]["wire"]
        and words["raw_pin"] == fixed["sha256"] == a["pins"]["contender_fixed.npz"],
        "same native wire",
    )
    for r in fixed["runs"]:
        require(
            r["max_error"] == a["fixed_error"][r["label"]] < 2e-16
            and r["phase_overlap"] == 0
            and r["after"]["fires"] == (4 if abs(r["j"]) == 0.001 else 0),
            "lifted fixed states",
        )
    gaps = []
    for run, p in zip(words["runs"], [1, 2, 5, 10], strict=True):
        require(run["first"] == p and len(run["frames"]) == 11, "word period")
        for f in run["frames"]:
            require(
                f["fires"] == 4
                and f["prediction_sup"] < 3.2e-16
                and f["site_power_sup"] < 2e-18
                and f["h_sup"] < 8e-18
                and (f["return_sup"] < 1e-13) == (f["t"] % p == 0),
                "word contrast",
            )
            if f["t"] % p:
                gaps.append(f["return_sup"])
    require(
        len(gaps) == a["nonreturns"] == 22
        and sum(x < 0.0019 for x in gaps) == a["misses_0019"] == 11,
        "retained misses",
    )
    q = Fraction
    n = q(a["guard"])
    u = q(6, 55)
    m = 16 * n * n / (q(16, 11) + 32 * u * u)
    h = m - q(1, 2**20)
    y = h / (2 + 4 * h)
    L = (1 + y) / (1 - y) * (1 + 2 * m * (1 + y * y) / (1 - y * y))
    budget = docs["turnbudget"]
    b = (budget["transfer"] + 2) * (L - 1 + h * L)
    require(
        n == q(".00251")
        and a["feedback_e9"] - 1 < b * 10**9 <= a["feedback_e9"] < 430000000,
        "reserve",
    )
    amt = (
        q(budget["prior_abs_max"])
        + q(".000055") * q(budget["guard"])
        + q(budget["drift_e9"], 10**9)
        + 2 * q(".00001")
    )
    require(
        amt == q(a["drift_total"]) < q(".00180944")
        and q(".00180944") ** 2
        < 4 * q("2.73535252") ** 2 * q(docs["entryangle"]["threshold_sq"]),
        "section error allowance",
    )


def verify_birth():
    # Check margins of the rational specialization, not the density argument.
    q = Fraction
    u, tau, h = q(6, 55), q(1, 2**20), q(".97673")
    hi, lo = q(".15"), q(".07")
    gate = 1 - u - 14 * hi * tau / h
    require(
        8 / (8 + 36 * (hi - u)) > q(".8")
        and 8 / (8 + 36 * (lo - u)) < q("1.25")
        and (u + tau) / gate < hi
        and 2 * tau / gate < 3 * tau
        and 64 * 4 * tau**2 / (q(16, 11) - 448 * 4 * tau**2) < tau,
        "formal competition branches",
    )
    require(
        100 * q("1.25") ** 10 * 3 * tau < q(".8") ** 10
        and 36 * (u + tau) / (q(16, 11) + 24 * u) < q(".965")
        and 8 * q(".977") * (u + tau) / q(16, 11) < q(".59"),
        "prefix and mean margins",
    )


def verify_contest(docs, traces):
    verify_birth()
    a = docs["contestfield"]
    native = traces["contender.json"]
    scout = traces["contender_scout.json"]
    require(
        native["sha"] == a["wire"] == scout["sha"]
        and native["audit"]["passed"]
        and native["species"] == 878
        and native["terms"] == 14078
        and native["seed"] == 7791,
        "competition wiring",
    )
    lo, hi = [Fraction(v, 10**15) for v in a["H_e15"]]

    def cubic(x):
        return (x + Fraction(1, 2**20)) * (Fraction(16, 11) + 64 * x * x) - 64 * x * x

    require(
        cubic(lo) < 0 < cubic(hi)
        and lo <= native["H"] <= hi
        and abs(native["residual"]) > 9e-7,
        "gain correction",
    )
    runs = {r["kind"]: r for r in native["runs"]}
    require(
        a["scout_failure"]
        and max(h["contender_error"] for h in scout["runs"][0]["history"]) > 0.9
        and max(h["contender_error"] for r in runs.values() for h in r["history"])
        < 5.06e-14
        and max(h.get("gate_error", 0) for r in runs.values() for h in r["history"])
        < 4.44e-17,
        "duplicate correction",
    )
    for name in ("iid", "perturbed"):
        r = runs[name]
        require(
            r["resolved"] == runs["fixed"]["resolved"] == r["expected"]
            and [len(c) for c in r["loops"]] == a["lengths"] == [2] * 12
            and next(h["t"] for h in r["history"] if h["unresolved"] == 0) == 15
            and r["section"][-1]["error"] < 2.13e-16,
            "winner map",
        )
    require(
        runs["iid"]["section"][-1]["norm"] == a["last_norm"] < 0.0025
        and runs["tie"]["history"][30]["unresolved"]
        == runs["cold"]["history"][2]["dead"]
        == 125,
        "refusals",
    )
    raw = traces["contender_raw.json"]
    gram = traces["contender_gram.json"]
    birth = docs["fieldbirth"]
    require(
        raw["sha"] == a["wire"]
        and gram["pin"] == birth["pins"]["engine/contender_raw.json"],
        "raw graph",
    )
    lengths = []
    flips = []
    for seed, r, g, b in zip(
        range(94001, 94005), raw["runs"], gram["runs"], birth["runs"], strict=True
    ):
        hist = r["history"]
        require(
            seed == r["seed"] == g["seed"] == b["seed"]
            and r["mask"] == r["actual"]
            and next(h["t"] for h in hist if h["unresolved"] + h["dead"] == 0)
            == b["first"]
            <= 16
            and not any(h["positive_h"] for h in hist[1:]),
            "raw start",
        )
        require(
            [len(c["sites"]) for c in r["cycles"]] == b["lengths"]
            and all(not any(c["winding"]) for c in r["cycles"]),
            "contractible cycles",
        )
        lengths.extend(b["lengths"])
        js = g["currents101_120"]
        for t, (j, h) in enumerate(zip(js, hist[101:], strict=True), 101):
            for i, (row, value, c) in enumerate(
                zip(g["gram"], h["projection"], r["cycles"], strict=True)
            ):
                require(
                    abs(
                        sum(x * y for x, y in zip(row, j, strict=True))
                        - value * c["unit_cost"] ** 0.5
                    )
                    < 2e-22,
                    "joint fit",
                )
                if t >= 111:
                    require(
                        abs(j[i]) > 6.94379e-12
                        and abs(j[i] - js[t - 111][i]) < 1.52e-16,
                        "finite coefficient",
                    )
                    if j[i] * value < 0:
                        flips.append((seed, t, i))
    require(
        lengths.count(2) == 35
        and lengths.count(4) == 2
        and 10 * len(lengths) == birth["compared"] == 370
        and flips == [(94002, 120, 9), (94004, 120, 8)],
        "projection sign controls",
    )


def verify_budget(docs):
    a = docs["turnbudget"]
    e = docs["turnescape"]
    q = Fraction
    cap = q(a["guard"])
    K = a["transfer"]
    prior = q(a["prior_abs_max"])
    require(
        cap == q(e["guard"]) == q(1, 400)
        and prior == q(1, 5000)
        and K == 1940
        and a["bessel"] == 4 * K,
        "full ball",
    )
    pos, neg = q(".08"), q(".34")
    b = 1 / (1 - neg) + 2 * q(".508") + q(2, 3) * q(".56")
    require(
        1 / (8 * pos) - 1 / (1 - pos) - q(".102") * q(8, 3) - 1 / (8 - pos) > q(".07")
        and b * neg < q(".99")
        and 100 * (1 + 4 * b + 4 * q(22, 7) * q(".508") * q(".59")) < K,
        "endpoint cuts",
    )
    scale = q("3.14") * q(".286")
    require(
        (24 / scale) ** 2 * q(8, 6) < 1400**2 * pos**3
        and (24 / scale) ** 2 * 8 < 1924**2 * neg**6
        and 1924 + 5 < K,
        "interior cuts",
    )
    feedback = q((K + 2) * sum(e["upper_e9"][:2]), 10**9)
    L = q("1.000163")
    gain = 16 / (q(16, 11) + 32 * q(6, 55) ** 2)
    y = (gain * cap**2 - q(1, 2**20)) / 2
    require(
        feedback == q(a["feedback_e9"], 10**9) < q(".420")
        and 1 + q(e["upper_e9"][0], 10**9) < L
        and 2 * y / (1 - y) < q(".000055")
        and 2 * gain * cap / (1 - y) ** 2 < q(".044"),
        "feedback and conversion",
    )
    price = q(".044") / 4 * L**2 * a["bessel"] * (cap / q(".580")) ** 2
    drift = q(a["drift_e9"], 10**9)
    cost = q(docs["freearrows"]["T_e16"][0], 10**16)
    total = drift + q(".000055") * cap
    require(
        drift - q(1, 10**9) < price <= drift
        and (total + prior) ** 2 < 4 * cost**2 * q(docs["entryangle"]["threshold_sq"])
        and total / cost < q(a["zero_overlap_current_e9"], 10**9) == q(".000582"),
        "prior and zero-overlap margins",
    )


def verify_price(docs):
    a = docs["turnprice"]
    lo, hi = (Fraction(t, 10**16) for t in docs["freearrows"]["T_e16"])
    r2 = Fraction(docs["entryangle"]["threshold_sq"])
    cap = Fraction(a["exclude_through"])
    margin = Fraction(a["margin"])
    h = Fraction(54, 10**6)
    require(
        cap == Fraction(".001295") and margin == Fraction(7, 10**7), "formation cap"
    )
    # Compare sqrt(A) > sqrt(B) + slack without rounding either radical.
    A = (2 * lo + Fraction(1, 2)) ** 2 * r2
    B = (hi - Fraction(1, 4)) * (cap**2 - r2)
    slack = margin + 3 * h * cap
    gap = A - B - slack**2
    require(
        B > 0 and gap > 0 and gap**2 > 4 * B * slack**2 and h * cap < margin,
        "invariant interval",
    )
    left, right = (Fraction(t, 10**11) for t in a["minimum_norm_e11"])
    require(
        left**2 < 4 * lo * r2 < 4 * hi * r2 < right**2
        and cap**2 > Fraction(7, 5) * 4 * hi * r2,
        "active infimum",
    )
    j = Fraction(a["feasible_current"])
    require(
        j == Fraction(".00072")
        and j**2 > 4 * r2
        and (hi - 1 + (1 + h) ** 2) * j**2
        <= Fraction(a["cost_upper_e15"], 10**15)
        < Fraction(".0012") ** 2,
        "active preparation",
    )


def verify_escape(docs, traces):
    verify_budget(docs)
    verify_price(docs)
    a = docs["turnescape"]
    raw = traces["flag_gain.json"]
    require(
        (raw["size"], raw["full"], raw["reduced"]) == (5, 3504, 153)
        and raw["dc_error"] < 1e-12,
        "finite tangent sector",
    )
    require(
        a["guard"] == "1/400"
        and a["transfer"] == 3100
        and a["endpoint_pv_e9"] == [1324631579, 2859921569],
        "resolvent prices",
    )
    cap = Fraction(a["guard"])
    coeff = 16 / (Fraction(16, 11) + 32 * Fraction(6, 55) ** 2)
    m = coeff * cap**2
    h = m - Fraction(1, 2**20)
    y = h / (2 + 4 * h)
    c = (1 - y * y) / (1 + y * y)
    slope = (1 + y) / (1 - y) * (1 + 2 * m / c)
    gain = (slope - 1 + h * slope) * (a["transfer"] + 2)
    require(
        [-(v * 10**9 // -1) for v in (slope - 1, h * slope, gain)] == a["upper_e9"]
        and gain < Fraction(671, 1000),
        "transformed small gain",
    )
    price = Fraction(docs["freearrows"]["T_e16"][1], 10**16)
    for panel, row in zip(a["panels"], raw["rows"], strict=True):
        j, det = map(Fraction, panel[:2])
        x = j / 2
        h = max(Fraction(), coeff * x * x - Fraction(1, 2**20))
        y = h / (2 + 4 * h)
        p = x * (1 + y) / (1 - y)
        rate = 2 * coeff * x / ((1 + 2 * h) ** 2 * (1 + y * y)) if h else 0
        require(
            det == (1 + p * rate) ** 4
            and (det > 1) == bool(h)
            and float(j) == row["j"],
            "finite determinant",
        )
        require(
            (price - 1) * j * j + 4 * p * p < cap * cap and row["norm"] < float(cap),
            "both volume guards",
        )
        require(
            row["expanding"] == panel[2] == (152 if h else 0)
            and row["radius"] == panel[3]
            and (row["radius"] > 1 + 1e-10) == bool(h),
            "modal counts",
        )


def verify_loop(a, raw):
    panel = {(r["axis"], r["d"], r["reverse"]): r for r in raw["rows"]}
    expected = {
        (axis, d, rev)
        for axis in ("x", "z")
        for d in range(2 if axis == "x" else 1, 5)
        for rev in (False, True)
    }
    require(
        a["orders"] == [384, 96] and raw["max_order_difference"] < 1e-12,
        "loop integration",
    )
    for axis, d, rev, t, b in a["scaled_1e10"]:
        expected.remove((axis, d, rev))
        row = panel[axis, d, rev]
        for key, (lo, hi) in (("T12", t), ("Bz", b)):
            require(
                lo <= Fraction(row[key]) * 10**10 <= hi and lo * hi > 0,
                "signed interval",
            )
        positive = not rev if axis == "z" else rev and d >= 3
        require((t[0] > 0) == positive, "orientation")
        if axis == "x" and d == 2:
            require(b[0] > 0 > t[1], "near-field exception")
    s = a["s_e10"]
    require(
        not expected and s[1][0] * 5 > s[0][1] and s[3][0] * 25 > 9 * s[2][1],
        "moment ratios",
    )


def verify_trigger(docs, traces):
    verify_loop(docs["loopfield"], traces["flag_loopfield.json"])
    a = docs["triggerport"]
    raw = traces["triggerport.json"]
    scout = traces["triggerport_scout.json"]
    require(
        raw["audit"]["passed"]
        and raw["sha"] == a["wire"]
        and raw["species"] == 820
        and raw["terms"] == 10698,
        "trigger graph",
    )
    require(
        scout["accepted"] == a["pins"]["engine/triggerport.json"]
        and [t["peak"] for t in scout["rejected"]] == a["discarded"]
        and len(a["discarded"]) == 2,
        "discarded loads",
    )
    runs = raw["runs"]
    frames = [(key, r) for key, t in runs.items() for r in t["records"]]
    require(
        len(runs) == 13
        and len(frames) == a["frames"] == 65
        and a["peak"] < 6.23e-16
        and max(max(r["errors"].values()) for _, r in frames) < 6.35e-16,
        "trigger traces",
    )
    hits = {
        (name, r["t"] + 5, tuple(v[:4])): v[4]
        for name, r in frames
        for v in r.get("fires", [])
    }
    require(
        len(hits) == len(a["hits"]) == 6
        and sorted(t for _, t, _ in hits) == [5] * 4 + [35] * 2
        and all(
            abs(hits[key, t, tuple(pos)] - value) < 2.19e-18
            for key, t, pos, value in a["hits"]
        ),
        "trigger coordinates",
    )
    e = docs["entryangle"]
    panel = traces["flag_correlation.json"]
    require(
        e["threshold_sq"] == str((Fraction(16, 11) + 32 * Fraction(6, 55) ** 2) / 2**24)
        and e["competitor"] == [4, 0, "-157/512"],
        "incident threshold",
    )
    require(
        e["rows"] == len(panel["exact_nonnegative"]) == 33
        and e["compared"] == 260
        and e["error"] < 4.75e-14
        and panel["exact_nonnegative"][4][0] == "-157/512",
        "finite lags",
    )
    for t in docs["freearrows"]["T_e16"]:
        b = Fraction(10**16, 4 * t)
        for k, v in [
            ("incident_sq_e20", Fraction(e["threshold_sq"]) * 10**20 / (1 - b)),
            ("fraction_coefficient_e26", b * 10**26 / (2**40 * (1 - b))),
        ]:
            lo, hi = e[k]
            require(lo <= v <= hi and hi - lo == 1, "onset price")


def verify_cycles(docs, traces):
    verify_trigger(docs, traces)
    a = docs["cyclecapture"]
    panel = traces["flag_selector.json"]
    require(
        a["wire"] == panel["sha"]
        and panel["audit"]["passed"]
        and panel["species"] == 331
        and panel["shape"] == [5, 5, 5],
        "selector graph",
    )
    runs = panel["runs"]
    frames = [r for t in runs.values() for r in t["records"]]
    require(
        len(runs) == 15
        and len(frames) == a["frames"] == 105
        and sum("j" in r for r in frames) == 90
        and max(a["errors"].values()) < 7.81e-13,
        "integer selector check",
    )
    require(
        all(
            [r["t"] for r in t["records"]] == list(range(0, 31, 5))
            and t["maxima"]["stock"] < 1.4e-12
            for t in runs.values()
        ),
        "section timing",
    )
    require(0 < runs["square_blank"]["maxima"]["stock"] < 3e-23, "retain blank leakage")
    # Sum closed even walks by their number of x steps. Invert before rounding.
    t = Fraction(7, 6)
    for n in range(0, 128, 2):
        count = sum(
            comb(n, k) * comb(k, k // 2) * comb(n - k, (n - k) // 2) ** 2
            for k in range(0, n + 1, 2)
        )
        t += Fraction(2 * count, 15 * 10**n)
    tail = Fraction(3, 5) ** 128 / 3
    pair = [(t - tail) * 10**12, (t + tail) * 10**12]
    require(
        a["pair_e12"][0] <= pair[0] <= pair[1] <= a["pair_e12"][1], "pair stiffness"
    )
    for key, cost, factor in [
        ("pair_capture_e12", pair, 2),
        ("square_capture_e12", docs["freearrows"]["T_e16"], 1),
        ("square_single_e12", docs["freearrows"]["T_e16"], 4),
    ]:
        scale = 10 ** (24 if factor == 2 else 28)
        lo, hi = a[key]
        require(
            lo * factor * cost[1] <= scale <= hi * factor * cost[0] and hi - lo == 1,
            "current fraction",
        )


def verify_pulse(a, raw):
    require(
        a["ranks"] == [11, 6, 12]
        and a["directions"] == 15
        and a["static_x"] == ["79/200", "5183/11980"]
        and a["test"] != a["dual"],
        "pulse ambiguity",
    )
    require(
        len(a["pulse_error"]) == 4 and max(a["pulse_error"]) < 5.4e-15,
        "pulse moment errors",
    )
    first, second = raw["controls"]
    for result in [first, second]:
        for key, target in [("A", [10 / 7, 10 / 7, 1]), ("C", [1, 1, 127 / 121])]:
            require(
                all(
                    abs(result[key][i][j] - (target[i] if i == j else 0)) < 1e-13
                    for i, j in product(range(3), repeat=2)
                ),
                "three axis inverse",
            )
        x, _, z, _, _ = result["rows"]
        require(
            abs(x["weights"][0][2][2] - 6 / 127) < 1e-13
            and abs(x["weights"][1][2][2] - 121 / 127) < 1e-13
            and len(z["weights"]) == 2,
            "merged frequency",
        )
    for left, right in zip(first["rows"], second["rows"], strict=True):
        require(
            left["h"] == right["h"]
            and all(
                abs(u[i][j] - v[i][j]) < 1e-12
                for u, v in zip(left["weights"], right["weights"], strict=True)
                for i, j in product(range(3), repeat=2)
            ),
            "orientation ambiguity",
        )


def verify_arrows(docs, traces):
    verify_pulse(docs["pulseinverse"], traces["flag_pulse.json"])
    a = docs["freearrows"]
    raw = traces["flag_square.json"]
    x = Fraction(25, 36)
    require(
        Fraction(a["beta_upper"])
        == 4 * ((1 + x) / (1 - x) ** 3 - 1) / (6 * 128)
        == Fraction(77725, 255552),
        "cycle bound",
    )
    require(
        a["T_e16"] == [27353525200485758, 27353525200485759]
        and a["beta4_e16"] == [5641722100651, 5641722100652],
        "square intervals",
    )
    quad = raw["infinite"][-1]
    require(
        quad["order"] == 192
        and a["order"] == 128
        and a["quad_outside"] == [True, True],
        "two quadrature misses",
    )
    for key, interval, side in [("T", "T_e16", -1), ("dilute", "beta4_e16", 1)]:
        lo, hi = a[interval]
        v = Fraction(quad[key]) * 10**16
        require(
            lo - 1000 < v < hi + 1000 and (v < lo if side < 0 else v > hi),
            "directed price vs quadrature",
        )
    front, back = raw["controls"]
    require(
        front["norm_squared"] == back["norm_squared"] == a["cell_T"] == "121/48",
        "periodic price",
    )
    require(
        len(front["rows"]) == len(back["rows"]) == 5 and a["branches"] == 20,
        "orientation samples",
    )
    for u, v, pair in zip(front["rows"], back["rows"], a["squares"], strict=True):
        require(
            u["direction"] == v["direction"]
            and all(
                abs(b + c) < 1e-14
                for b, c in zip(u["coupling_over_i"], v["coupling_over_i"], strict=True)
            ),
            "area reversal",
        )
        for row in (u, v):
            require(
                row["squares"] == pair
                and all(
                    abs(s - float(Fraction(q)) ** 0.5) < 7.1e-10
                    for s, q in zip(row["measured"], pair, strict=True)
                ),
                "square speeds",
            )
    require(
        a["max_signed_error"] < 3.1e-16 and a["max_velocity_error"] < 7.1e-10,
        "square comparisons",
    )


def verify_medium(docs, traces):
    verify_arrows(docs, traces)
    a = docs["signmedium"]
    rows = traces["flag_wrap.json"]["rows"]
    require(len(rows) == a["samples"] == 26, "wrap panel")
    dc = [x for x in rows if x["r"] == 0]
    require(
        len(dc) == 2
        and all(
            x["fixed"] == 66
            and abs(x["gram"][0]) < 1e-12
            and x["gram"][1] > 0.12
            and x["slow_E"][0] < 1e-20
            for x in dc
        ),
        "counterflow",
    )
    small = [x for x in rows if x["r"] == 0.0001]
    require(
        len(small) == a["small"] == 8 and a["max_slope_error"] < 5.56e-10,
        "small momenta",
    )

    def speed(levels):
        f = [Fraction(i, 2) for i in levels]
        return sum(1 / (16 * (1 - v * v)) for v in f) / sum(
            (3 - v - v * v) / (4 * (1 - v * v)) for v in f
        )

    rates = [speed([1, 1]), speed([1, 0])]
    require(list(map(str, rates)) == a["hidden_sq"], "layout rates")
    for x in small:
        h = x["direction"]
        require(
            x["relative_static_error"] < 2e-11
            and abs(x["scaled_cost"] - int(not h[0])) < 4e-9,
            "wrap static",
        )
        if h[0]:
            s = (
                float(rates[int(x["lines"][1] == [1, 0])]) / sum(v * v for v in h)
            ) ** 0.5 * abs(h[0])
            require(
                len(x["moving"]) == 6
                and abs(x["moving"][3] - s) < 6e-10
                and x["extra_E"] < 2e-19,
                "extra pair",
            )
    lo, hi = [Fraction(v, 10**12) for v in docs["portsettle"]["gram_e12"][0]]
    require(
        [Fraction(x) for x in a["fair_kappa"]]
        == [Fraction(1, 9), 4 * hi / (1 + 4 * hi)],
        "fair signs",
    )
    left, right = a["dilute_coefficient_e10"]
    require(left <= 10**10 / (8 * hi) <= 10**10 / (8 * lo) <= right, "dilute slope")


def verify_ports(docs, traces):
    verify_medium(docs, traces)
    raw = docs["reactor"]
    runs = traces["flag_exchange.json"]
    require(
        raw["wire"] == runs["sha"]
        and len(runs["runs"]) == raw["starts"] == 15
        and raw["frames"] == 135
        and raw["compared"] == 1800
        and raw["miss_2e12"] == 6
        and 2e-12 < raw["max_error"] < 3e-12,
        "exchange comparison",
    )
    currents = raw["first_currents"]
    require(
        currents["x_origin"] == ["0", "-1/32", "1/128"]
        and currents["y_origin"] == ["0", "-1/32", "-3/256"]
        and currents["blank_both"] == ["0"] * 3,
        "arrival controls",
    )
    static = docs["portsettle"]
    quad = traces["flag_static.json"]["panel"][-1]
    require(
        static["central_float_outside"]
        and static["orders"] == [768, 128]
        and quad["order"] == 96,
        "unrounded self miss",
    )
    for v, (lo, hi) in zip(
        quad["G"] + quad["induced"],
        static["gram_e12"] + static["induced_e12"],
        strict=True,
    ):
        require(lo <= v * 1e12 <= hi, "rounded static interval")
    periodic = docs["reactioncone"]
    single = traces["flag_period.json"]
    dc = traces["flag_modes.json"]["dc"]
    require(
        (dc["fixed"], dc["minus"]) == (11, 16) and dc["slow_weight"][0] < 1e-20,
        "uniform ports",
    )
    require(
        single["hot"] == periodic["G"] == "7/48"
        and single["chi"] == periodic["chi"] == "3/14"
        and single["kappa"] == periodic["screen"] == "14/17",
        "single periodic port",
    )
    require(
        periodic["slope_max"] < 1e-9
        and periodic["cost_max"] < 2e-9
        and len(single["rows"]) == 12
        and all(
            t["err"] < 1e-9 and t["cost_error"] < 2e-9 for t in single["rows"][3::4]
        ),
        "finite momentum comparison",
    )


def verify_marker(docs, traces):
    import numpy as np

    power = docs["driftpower"]
    single = traces["single_marker.json"]
    require(
        single["sha"] == docs["lossmotion"]["wire"]
        and sum(len(r) for r in single["runs"].values())
        == power["single_frames"]
        == 292,
        "blank-field panel",
    )
    require(
        [single["runs"]["positive"][i]["field_stock"] for i in (30, 60)]
        == power["still_field"]
        and max(r["q_error"] for run in single["runs"].values() for r in run) < 4e-12,
        "stationary remnant",
    )
    # Independent numerical rank on the symmetric basis, c=3 and v=2e₁.
    basis = np.eye(36).reshape(6, 6, 6, 6)[np.triu_indices(6)]
    basis = basis + basis.transpose(0, 2, 1)
    ranks = []
    for ratio in (1, 0, -1):
        blocks = []
        for axis in np.eye(3):
            k = 3 * np.cross(axis, np.eye(3)).T
            drift = np.outer([2, 0, 0], axis)
            h = np.block([[drift, k], [-k, ratio * drift]])
            blocks.append((basis @ h - h.T @ basis).reshape(21, 36))
        ranks.append(int(np.linalg.matrix_rank(np.hstack(blocks))))
    require(ranks == power["linear_ranks"] == [20, 21, 21], "symmetrizer rank")
    loss = docs["lossmotion"]
    native = traces["mobile_marker.json"]
    require(
        native["sha"] == loss["wire"]
        and native["audit"]["passed"]
        and native["U"] == loss["raw_mean"],
        "marker wiring",
    )
    require(
        loss["steps"] == 432
        and loss["frames"] == 438
        and loss["terminal_and_error"].keys() == native["runs"].keys(),
        "trial counts",
    )
    for name, (stock, _) in loss["terminal_and_error"].items():
        trial = native["runs"][name]
        frames = trial["frames"]
        require(
            len(frames) == 73
            and max(r["defect"] for r in frames) < 4e-12
            and trial["balance"] < 3e-12
            and abs(float(Fraction(stock)) - frames[-1]["field_stock"]) < 3e-12,
            "marker replay",
        )
    drift = docs["driftfield"]
    modes = traces["marker_modes.json"]
    require(
        drift["modal_samples"] == len(modes["tests"]) + len(modes["cone"]) == 68,
        "modal samples",
    )
    require(
        [drift["steady_integer_period_min"], drift["uniform_subsonic_start"]] == [4, 5],
        "sonic endpoint",
    )
    bound = Fraction(drift["norm2_upper"])
    require(
        3**0.5 * pi / 2 + (2 / 0.16) ** 2 * (1 + 1 / (2 * pi * pi))
        < float(bound)
        < 13**2
        and Fraction(26, 1000) < Fraction(loss["raw_mean"]),
        "rail margin",
    )
    require(max(r["residual"] for r in modes["cone"]) < 4.1e-8, "resonance precision")
    for i, limits in enumerate(drift["max_errors"]):
        for k, limit in zip(("err", "dipole_err"), limits, strict=True):
            require(max(r[k] for r in modes["tests"][i::3]) == limit, "modal control")


def verify_direction(docs):
    traces = {}
    for key in (
        "allways",
        "samesignal",
        "fieldchoice2",
        "basincover",
        "memorysize",
        "fluxread",
        "fluxstock",
        "mobileflux",
        "lossmotion",
        "driftfield",
        "driftpower",
        "filterlaw",
        "readpole",
        "reactor",
        "portsettle",
        "reactioncone",
        "signmedium",
        "freearrows",
        "pulseinverse",
        "cyclecapture",
        "triggerport",
        "entryangle",
        "loopfield",
        "turnescape",
        "turnprice",
        "turnbudget",
        "contestfield",
        "fieldbirth",
    ):
        for file, digest in docs[key]["pins"].items():
            stem = file.split("/")[0]
            if stem == "engine":
                traces[file.split("/")[1]] = pinned(
                    ROOT / "work/geodesic_lab/natural" / file.split("/")[1], digest
                )
            elif stem in PINS:
                require(PINS[stem] == digest, "direction dependencies")
            else:
                pinned(ROOT / "work/geodesic_correspondence" / file, digest)
    verify_recordcost(docs)
    extent = docs["priceextent"]
    require(extent["idle"] and len(extent["bounds"]) == 12, "idle fronts")
    u = Fraction(6, 55) + Fraction(1, 2**20)
    for n, row in enumerate(extent["bounds"], 1):
        e = Fraction(1, 400000) * ((u / Fraction("1.01")) ** 10 / 4) ** n
        loss = Fraction(1, 4000000 * 16**n) * (1 - 1 / (1 + (1 - u) * e) ** 2)
        require(
            row["distance"] == 2 * n
            and Fraction(row["loss_floor"]) == Fraction(".999") ** 2 * loss > 0,
            "front loss with conservative .999² adjustment",
        )
    patch = docs["idlepatch"]
    require(
        patch["pins"]
        == {
            k + "/audit.json": PINS[k]
            for k in ("cubeprice", "waveprice", "coldcontact")
        }
        and patch["base"] == 7,
        "idle patch dependencies",
    )
    require(
        patch["rows"]
        == [
            {
                "radius": r,
                "idle_cells": (4 * r + 2) ** 3,
                "transfer_cells": (4 * (r + 1) + 1) ** 3,
            }
            for r in range(5)
        ],
        "idle collar and transfer volumes",
    )
    require(
        Fraction(1, 2) - Fraction(7, 20) > Fraction(1, 8)
        and 24 * 8 == 192
        and sum(
            Fraction(7, 10) ** k / divisor for k, divisor in enumerate((1, 1, 2, 6, 24))
        )
        > 2,
        "disjoint box lower tail constants",
    )
    renewal = docs["reassembly"]
    require(
        renewal["samples"] == 9924
        and max(renewal["maximum"], renewal["raw_peak"]) < 1e-12
        and renewal["bright"][:3] == [[0] * 4, [0.25, 0, 0, 0], [0, 0.25, 0.125, 0]]
        and [x[0] for x in renewal["timing"]] == [-14, -13, 13, 14]
        and all(
            renewal["pins"][k + "/audit.json"] == PINS[k]
            for k in ("eventclock", "wavework")
        ),
        "carrier histories",
    )
    for k, d24, r25, d26, _, d28, bypass in renewal["timing"]:
        require(
            abs(d24) < 0.020
            and abs(bypass) < 0.020
            and abs(d26 - r25 / 4 - bypass) < 1e-14
            and k * r25 > 0
            and (d26 > 0.027 if k > 0 else d26 < 0 and d28 > 0.027),
            "relay timing",
        )
    for label in ("carrier_paths", "carrier_phase", "carrier_renewal"):
        history = pinned(
            ROOT / "work/geodesic_lab/natural" / (label + ".json"),
            renewal["pins"]["engine/" + label + ".json"],
        )
        require(
            history["graph"]["sha"] == renewal["graph"]
            and history["graph"]["audit"]["passed"],
            "common audited graph",
        )
    cover = docs["localspectrum/cover"]
    require(cover["cases"] == 756 and len(cover["rows"]) == 27, "fitted level controls")
    caps = []
    for n, k, b, m, cap, _ in cover["rows"]:
        require(m == 1 + 32 * k * 2**b, "grid size")
        extra = (2 * comb(m, k) - 1).bit_length()
        require(Fraction(cap) == Fraction(n + extra, n * b), "rounded information cost")
        caps.append(Fraction(cap))
    require(
        max(caps) > 1 and caps[-1] == Fraction(525517, 16777216),
        "vacuous and informative bounds",
    )
    spectrum = docs["localspectrum"]
    require(
        spectrum["comparisons"] == 8540
        and spectrum["tight"] == 960
        and len(spectrum["rows"]) == 5,
        "entropy split controls",
    )
    for n, count, raw, colored, menu, _, _ in spectrum["rows"]:
        require(
            count == 2**n
            and Fraction(raw) == Fraction(34, 25) ** n
            and Fraction(colored) == 1
            and Fraction(menu) < 1,
            "overlap correction",
        )
    left, zero, right = spectrum["uniform"]
    require(
        Fraction(left[0]) == -Fraction(right[0]) != 0
        and left[1] == right[1]
        and Fraction(zero[0]) == 0
        and all(Fraction(row[-1]) for row in spectrum["uniform"]),
        "regular charge signs",
    )
    bath, counters = docs["bathlimit"], docs["bathclock"]
    identity = docs["continuumid"]
    require(
        identity["rows"] == 50
        and len(identity["turns"]) == 5
        and identity["turns"][-1][-1] < 1 / 250
        and identity["modal_error"] < 1e-10
        and max(identity["errors"]) < 1e-11,
        "carrier controls",
    )
    flight = docs["bulkflight"]
    require(
        len(flight["hits"]) == 15
        and [(L, seed) for L, seed, sign, _ in flight["hits"] if sign < 0]
        == [(4, 48102), (4, 48103)],
        "finite negative exits",
    )
    require(
        len(flight["divisors"]) == 6
        and all(
            0.41817998 < t < 0.41818 and 0.29406164 < v < 0.29406166
            for _, t, v in flight["flow"]
        ),
        "slow flow quadrature",
    )
    lift = docs["chargelift"]
    require(
        len(lift["polynomials"]) == 2
        and 0.29405 < lift["barrier"] < 0.29406
        and 0.41038 < lift["first"] < 0.41039,
        "charged flight coefficients",
    )
    require(
        lift["crossed"] == 62
        and lift["maximum"] < 2.06e-6
        and lift["phase_error"] < 0.000451
        and 0.081 < lift["correlations"][0] < 0.082
        and 0.126 < lift["correlations"][1] < 0.127,
        "finite phase resolution and route controls",
    )
    death = docs["chargedeath"]
    t, n, err, tests = death["columns"]
    cp, cd, p, d, w = map(Fraction, death["margins"])
    require(
        t > 0.1967
        and n < 0.02147
        and err < 0.00017
        and tests < 0.051
        and cp > Fraction(47, 1000)
        and cd < Fraction(34, 1000)
        and min(p, d) > Fraction(1, 100)
        and w > Fraction(1, 500),
        "uniform charge absorption",
    )
    require(
        len(death["panel"]) == 16
        and all(
            x[1] < -3e-9 and x[2] < 0 and x[3] < 3.2e-16 and x[4] < 1.54e-9
            for x in death["panel"]
        ),
        "archived carrier log residuals",
    )
    spread = docs["firstspread"]
    require(
        spread["variance"] == 2
        and len(spread["panel"]) == 16
        and all(row[2] < 0.000206 and row[3] < 1.09e-8 for row in spread["panel"]),
        "uniform frozen carrier errors and launch variance",
    )
    age, counts, rms, drift = spread["spatial"]
    require(
        age == 2675935
        and counts == [1, 0, 0, 2, 4, 14, 17, 10, 11, 14]
        and rms < 6.79e-6
        and drift < 1.13e-7,
        "spatial first failure continuation",
    )
    budget = docs["wallbudget"]
    require(
        all(
            x < y
            for x, y in zip(
                budget["limits"], (0.151, 0.001, 0.001, 0.051, 0.243, 0.27), strict=True
            )
        )
        and min(budget["margins"]) > 1 / 40,
        "wall absorption with lag copy",
    )
    weak = budget["panel"]
    require(
        len(weak) == 32
        and all(
            abs(row[0]) == 1e-7 and row[3] < 1.2e-16 and row[4] < 1.1e-17
            for row in weak
        ),
        "archived uniform weak section work",
    )
    passage = docs["wallpassage"]
    require(
        passage["cone"][0] < 4
        and passage["cone"][1] < 0.25
        and len(passage["rows"]) == 4
        and all(q < 0.16 and b < 0.012 for _, _, q, b in passage["rows"]),
        "projected graph cone",
    )
    require(
        [(i, [row[0] for row in rec]) for i, rec in passage["cases"]]
        == [
            (7, [8, 20014880, 37348201, 53571463]),
            (11, [3, 4666992, 7864217, 10873817]),
        ],
        "reduced traversal sequence",
    )
    scatter = docs["railscatter"]
    require(
        len(scatter["kernel"]) == 2
        and all(n < 0.55 and t < 0.53 for n, t in scatter["kernel"])
        and max(map(max, scatter["memory"])) < 0.00017,
        "two-sided impulse estimates",
    )
    require(
        len(scatter["projection"]) == 4
        and all(
            f <= 2 and q < 0.151 and e < 0.05 and b < 0.219 and c < 0.011
            for f, q, e, b, c in scatter["projection"]
        ),
        "inverse contraction",
    )
    require(
        [(p["side"], p["count"], p["multi"], p["last"]) for p in scatter["panels"]]
        == [(3, 434, 364, 863), (4, 434, 393, 949)]
        and all(
            p["gain"][0] > 0
            and p["peak"] < 0.0002
            and len(p["masks"]) == 14
            and [i for i, _, m in p["masks"] if m] == [433, 433]
            for p in scatter["panels"]
        ),
        "asynchronous contacts and seam misses",
    )
    rigidity = docs["railrigidity"]

    left, right = map(Fraction, rigidity["ratios"])
    require(
        Fraction(75, 10**8) < left - right < Fraction(76, 10**8)
        and float(left - right) == rigidity["gap"],
        "strict interior loss gap",
    )
    require(
        len(rigidity["factors"]) == 4
        and all(map(Fraction, rigidity["factors"]))
        and [row[0] for row in rigidity["panel"]] == list(range(3, 11))
        and all(row[2] > 0 for row in rigidity["panel"]),
        "rank factors and finite controls",
    )
    flux = docs["railflux"]
    require(
        sum(flux["means"]) < 0.001 and flux["projection"] < 1e-14,
        "common branch projection",
    )
    panel, middle = flux["panel"], flux["middle"]
    require(
        len(panel) == len(middle) == 4
        and all(abs(q[3] - q[4]) > 0.1 for q in panel[:2])
        and panel[2][4] > panel[3][4]
        and all(abs(q[3] - q[4]) < 0.0002 for q in panel[2:] + middle),
        "retain outer rail misses",
    )
    require(
        all(
            abs(a[4] - b[4]) < 2e-7 for a, b in zip(middle[:2], middle[2:], strict=True)
        ),
        "matched intermediate gains",
    )
    charged = docs["chargedturn"]
    require(
        len(charged["ends"]) == 6
        and all(0.034 < k < 0.077 for _, k in charged["ends"])
        and 1.321 < charged["barrier"] < 1.322
        and 0.4103 < charged["speed"] < 0.4105,
        "charged first-contact bounds",
    )
    require(
        [row[8] for row in charged["panel"]]
        == ["turn", "turn", "turn", "opposite", "turn", "opposite"],
        "preserve finite large-step disagreement",
    )
    require(
        [row[:2] for row in charged["sweep"]] == [[k, 64] for k in range(4, 8)]
        and max(row[2] for row in charged["sweep"]) < 1.68
        and abs(sum(charged["prob"]) - 1) < 1e-12
        and 0.51564 < charged["prob"][2] < 0.51565,
        "unfitted first hits",
    )
    returns = docs["railreturn"]
    require(
        returns["critical"] == ["1.99871368486", "1.99871368487"]
        and len(returns["events"]) == 12
        and all(len(row) == 12 for row in returns["events"]),
        "flight intervals",
    )
    turn = docs["railturn"]
    inverse2 = sum(
        (b - a) / ((u + a * v) * (u + b * v))
        for a, b, u, v in (map(Fraction, row[2:]) for row in turn["cuts"])
    )
    require(
        inverse2 == Fraction(returns["second"]) > 1
        and 0.897687 < returns["averages"][0] < 0.897688,
        "reciprocal moments",
    )
    require(
        len(turn["contact"]) == 64
        and len(turn["outer"]) == 12
        and all(
            abs(row[3] - row[4]) < 5e-5 if abs(row[0]) < 2**-20 else row[-1] < 0
            for row in turn["contact"]
        ),
        "native scalar reversals",
    )
    cuts = [tuple(map(Fraction, row[2:])) for row in turn["cuts"]]
    require(
        len(cuts) == 3
        and cuts[0][0] == 0
        and cuts[-1][1] == 1
        and cuts[0][2] == sum(cuts[-1][2:])
        and all(
            b == c and u + b * v == w + c * y
            for (_, b, u, v), (c, _, w, y) in pairwise(cuts)
        )
        and all(a < b and abs(v) > Fraction(7, 5) for a, b, _, v in cuts),
        "continuous gain and seam slopes",
    )
    late = docs["latecharge"]
    require(
        late["pins"]
        == {k + "/audit.json": PINS[k] for k in ("bulkflight", "flightprice")}
        and sum(row[1] for row in late["coverage"]) == 5440,
        "late coverage inputs",
    )
    require(
        len(late["determinants"]) == 5
        and all(
            prod(shape) == n
            and int(trees) > 0
            and Fraction(det) >= Fraction(n, 16 ** (n - 1))
            for shape, n, trees, det in late["determinants"]
        ),
        "scalar precision determinant",
    )
    require(
        4 * Fraction(76, 10) / Fraction(79, 100) ** 3 < 64 and 64 + 8 < 128,
        "mean path slack",
    )
    price = docs["flightprice"]
    left, right = price["cert"]
    require(
        price["degree"] == 228
        and left[1][0] > 0 > right[1][1]
        and left[0] == 65142520
        and right[0] == 65142540
        and left[2][0] > 204907600
        and left[2][1] + Fraction(left[1][1] * (right[0] - left[0]), 10**8) < 204907620,
        "concave log normalizer",
    )
    exits = {
        (size, seed, tilt, shift): n
        for size, seed, tilt, shift, sign, n in price["hits"]
    }
    require(
        len(exits) == 32
        and exits[8, 48211, True, True] < exits[8, 48211, False, False]
        and all(
            exits[12, seed, True, True] > exits[12, seed, False, False]
            for seed in (48211, 48212)
        ),
        "mixed finite delays",
    )
    for doc in (
        bath,
        counters,
        identity,
        flight,
        price,
        turn,
        returns,
        charged,
        flux,
        scatter,
        passage,
        budget,
        spread,
        death,
        lift,
    ):
        for path, digest in doc["pins"].items():
            if path in (
                "bulkflight/audit.json",
                "latecharge/audit.json",
                "wallbudget/audit.json",
                "chargedturn/audit.json",
                "railreturn/audit.json",
                "railturn/audit.json",
            ):
                require(digest == PINS[path.split("/")[0]], "flight input")
                continue
            name = path.removeprefix("engine/")
            base = ROOT / (
                "work/geodesic_lab/natural"
                if name.endswith((".json", ".npz"))
                else "tools/atlas_tools/geodesic/encounter_studies"
            )
            require(
                sha256((base / name).read_bytes()).hexdigest() == digest,
                "population or carrier comparison input",
            )
    lo, hi = bath["variance_bracket"]
    require(
        counters["weak"] == PINS["bathlimit"]
        and 1.4 < lo < hi < 1.54
        and 0.274 < bath["drift"] < 0.275
        and len(bath["checks"]) == 16,
        "weak scalar controls",
    )
    hits = {
        (seed, kind): (counts, miss) for seed, kind, counts, miss in counters["counts"]
    }
    for seed, last in [(17441, 2929), (17442, 3332)]:
        require(
            hits[seed, "independent_1_1"][0][-1] == last
            and hits[seed, "shared_1_1"][0][-1] == 262144
            and hits[seed, "periodic_3_5"][1] == 6990,
            "prefix controls",
        )
    front = docs["recordfront"]
    require(
        front["pin"] == PINS["roughzero"]
        and Fraction(front["s"]) ** 2 + Fraction(front["c"]) ** 2 == 1
        and Fraction(-2, 2**20) < Fraction(front["s"]) < 0,
        "continued turn",
    )
    require(
        [row[:2] for row in front["pivots"]]
        == [[-1, "-1"]] + [[i, a] for i, a in product(range(6), ("0", front["s"]))]
        and all(min(Fraction(r), Fraction(t)) > 0 for _, _, r, t in front["pivots"]),
        "front and speed tests",
    )
    for radius, n, bound, first in front["bounds"]:
        require(
            Fraction(n) == Fraction(25 * (2 * radius + 1), 11)
            and Fraction(bound) == radius + Fraction(39 * radius + 25, 11)
            and first - 1 <= Fraction(bound) < first,
            "outward cutoff",
        )
    band = docs["recordband"]
    require(
        band["tests"]
        == [
            [
                p,
                d,
                int(2 * d in (p - 1, p + 1)) if p % 2 else 2 * int(2 * d == p),
                int(d == p),
                2 * int(d == 0),
                int(p == 1 and d == 0),
            ]
            for p in range(1, 13)
            for d in range(-p - 1, p + 2)
        ],
        "Laurent diagnostics",
    )
    cone = docs["fullcone"]
    boxes = pinned(
        ROOT / "work/geodesic_lab/natural/free_boxes.json",
        cone["pins"]["engine/free_boxes.json"],
    )
    require(
        cone["trials"] == 1440
        and cone["stationary"] == 80
        and boxes["prime"] == 65537
        and cone["prime"] == 1000003
        and cone["det"] == "-1/(256*(u**2 + v**2 - 1))"
        and cone["nodal"]
        == [[c, m, [0, 0, 0, 5 * (m % 2)]] for m, c in product(range(1, 10), (1, 2))],
        "nodal and offsite controls",
    )
    for panel, block in zip(cone["panels"], boxes["data"], strict=True):
        width = block["side"]
        tests = block["tests"]
        require(
            panel
            == [
                width,
                block["coefficient"],
                len(tests),
                sum(row[-1] > 0 for row in tests),
                sum(not any(row[1]) for row in tests),
                sum(row[0] >= width for row in tests),
            ],
            "translated cube totals",
        )
        for gap, shift, rank, miss in tests:
            require(rank + miss == 4 * width**3, "two complete scalar pairs")
            if not any(shift):
                require(
                    miss
                    == sum(
                        max(width - 2 * k, 0) ** 3 for k in (gap // 2, (gap + 1) // 2)
                    ),
                    "stationary overlap",
                )
            if gap >= width:
                require(
                    miss == int(gap == width and width % 2 and not any(shift)), "cutoff"
                )
    local = docs["localrecord"]
    require(
        all(
            local["pins"][k + "/audit.json"] == PINS[k]
            for k in ("chargeframe", "carrierrecord", "carrierpatch")
        )
        and local["counts"]
        == [
            [j, 3**10, t]
            for j, t in zip((4, 6, 9, 12), (9708, 17212, 21756, 22204), strict=True)
        ]
        and local["packing"]
        == [[n, r, 2**n - 1, 1] for n, r in product((9, 12), (1, 2))],
        "track chunks and disjoint packing",
    )
    require(
        [row[0] for row in local["rare"]] == [12, 15, 18]
        and all(
            Fraction(hit, 2**n) == Fraction(prob) < 1 < Fraction(bound)
            and 0 < Fraction(quarter) <= Fraction(smaller) < 1
            for n, hit, prob, bound, quarter, smaller in local["rare"]
        )
        and len(local["ratios"]) == 4
        and all(
            Fraction(z) * (2 - Fraction(d)) == Fraction(d) for d, z in local["ratios"]
        ),
        "vacuous binary and finite time controls",
    )
    patch = docs["carrierpatch"]
    native = pinned(
        ROOT / "work/geodesic_lab/natural/carrier_history.json",
        patch["pins"]["engine/carrier_history.json"],
    )
    pc = patch["checks"]
    require(
        all(
            patch["pins"][k + "/audit.json"] == PINS[k]
            for k in ("wavework", "carrierrecord")
        )
        and native["seed"] == 826031
        and len(native["errors"]) == 11
        and sum(e[4] is not None for e in native["errors"]) == 10
        and native["controls"]["initial_exact_zero_check_failed"]
        and 0
        < pc["zero"]
        < native["controls"]["decode_min_norm_exclusive"]
        < 1.73486e-5
        < pc["min_norm"]
        and pc["error_f"] < 8.35e-13
        and pc["error_g"] < 8.22e-13
        and pc["extra"] > 6.52e-6
        and all(
            x < y for x, y in zip(pc["local_F"], (0.00058330, 0.00007180), strict=True)
        ),
        "carrier aperture read and blank control",
    )
    hyper = [1, 3]
    for _ in range(17):
        hyper.append(6 * hyper[-1] - hyper[-2])
    require(
        [x[0] for x in patch["local"]] == [1, 2, 3, 4, 6, 8, 12, 16]
        and all(
            a == hyper[r]
            and b == hyper[r + 2]
            and Fraction(gap) == Fraction(1, 1000 * b)
            for r, a, b, gap in patch["local"]
        ),
        "matched aperture misses",
    )
    labels = docs["carrierrecord"]
    first, second = labels["controls"]
    require(
        all(
            labels["pins"][k + "/audit.json"] == PINS[k]
            for k in ("wavework", "chargeframe", "clockreturn")
        )
        and first["lag"] != second["lag"]
        and first["forward1"] == second["forward1"]
        and first["forward2"] != second["forward2"]
        and Fraction(labels["cost"]) == Fraction(31499, 500000000)
        and all(
            sum(map(Fraction, x["q"])) == Fraction(labels["charge"])
            and sum(map(Fraction, x["omitted"])) == 0
            and all(Fraction(v) for v in x["omitted"] + x["wrong_sign"])
            for x in (first, second)
        ),
        "three-frame ambiguity and neighbor correction",
    )
    frame = docs["chargeframe"]
    require(
        frame["prime"] == 65537
        and all(
            frame["pins"][k + "/audit.json"] == PINS[k]
            for k in ("wavework", "clockshift", "clockreturn")
        ),
        "reset antecedents",
    )
    resets = pinned(
        ROOT / "work/geodesic_lab/natural/clock_reset.json",
        frame["pins"]["engine/clock_reset.json"],
    )
    require(
        len(resets["rows"]) == 9
        and frame["ranks"] == 483
        and frame["separated"] == 306,
        "reset counts",
    )
    for row, panel in zip(resets["rows"], frame["panels"], strict=True):
        n = prod(row["shape"])
        scores = row["ranks"]
        require(
            panel
            == [
                row["seed"],
                n,
                row["kind"],
                len(scores),
                sum(len(t) == 4 and rank == 6 * n - 2 for t, rank in scores),
            ]
            and row["stop"] is None
            and row["available"] == 19,
            "reset dimensions",
        )
        for t, rank in scores:
            target = (
                4 * n - 1
                if row["kind"] == "line"
                else (len(t) + 1) * n - 1
                if t == list(range(len(t))) and len(t) < 5
                else min(6 * n - 2, len(t) * (2 * n - 1))
            )
            require(rank == target, "anchor spacing")
    require(
        len(frame["jetchecks"]) == 24
        and {(tuple(shape), gap) for shape, gap, _ in frame["jetchecks"]}
        == set(product(((2,), (3,), (5,), (2, 2)), (1, 2, 3, 4, 7, 13))),
        "jet sample",
    )
    for shape, gap, rank in frame["jetchecks"]:
        n = prod(shape)
        require(
            rank == (n if gap == 1 else 3 * n if gap == 2 else n * (2 * n + 1)),
            "jet brackets",
        )
    visits = docs["clockreturn"]
    require(
        visits["pins"] == {"clockshift/audit.json": PINS["clockshift"]}
        and visits["checks"] == 408
        and len(visits["formal"]) == 15
        and all(
            degree == gap // 2 + 1 and Fraction(coef) != 0
            for _, gap, degree, coef in visits["formal"]
        ),
        "gap leading terms",
    )
    require(
        {tuple(row[:3]) for row in visits["projected"]}
        == set(product((0, 1, -2), ("1", "5/8", "1/4", "-1/8"), (1, 2, 3, 8, 17, 34)))
        and all(
            rank == 1 + (mu != "1")
            and any(dj)
            and bool((dq[0] * dj[1] - dq[1] * dj[0]) % 65537) == (mu != "1")
            for _, mu, _, rank, dq, dj in visits["projected"]
        ),
        "projected charge and scalar columns",
    )
    shift = docs["clockshift"]
    require(
        shift["minor"] == "-2*v/w"
        and shift["bracket"] == "4*v*(u*w - 1)/(u + w + 1)"
        and shift["prime"] == 65537
        and all(
            shift["pins"][k + "/audit.json"] == PINS[k]
            for k in ("wavework", "meanescape", "clockrank", "eventclock")
        ),
        "shear witnesses",
    )
    words = pinned(
        ROOT / "work/geodesic_lab/natural/clock_word.json",
        shift["pins"]["engine/clock_word.json"],
    )
    tests = shift["tests"]
    require(
        [x["minor"] for x in tests[:2]] == [34975, 49312]
        and all(
            row["ranks"] == test["ranks"]
            for row, test in zip(words["trials"], tests[:2], strict=True)
        )
        and [x["ranks"] for x in tests[:5]]
        == [list(range(i, i + 5)) for i in (11, 17, 161, 161, 5)]
        and tests[3]["charge"] == 0
        and [x["ranks"][-1] for x in tests[5:]] == [110, 111, 111],
        "word rank and deficient controls",
    )
    memory = docs["renewmemory"]
    require(
        memory["pins"] == {"eventclock/audit.json": PINS["eventclock"]}
        and [r[0] for r in memory["rows"]]
        == [1 / d for d in (2, 4, 16, 256, 4096, 65536)]
        and memory["rows"][-1][1:4] == [38882, 6, 131072]
        and all(
            0 < first <= n == 131072
            and abs(count / n - density) < 0.0002
            and left == right == 51357
            for _, first, count, n, density, left, right in memory["rows"]
        ),
        "relative wrap timing",
    )
    events = docs["eventclock"]
    require(
        events["pins"]
        == {k + "/audit.json": PINS[k] for k in ("clockrank", "gapclock")}
        and [x[0] for x in events["first5"]] == [24, 20, 15, 10, 5]
        and events["rows"][-1][:2] == [2343069, 918077]
        and events["within"] == 1482437
        and int(events["margin_units"]) > 2343069
        and all(
            n * int(events["turn_floor"]) // int(events["scale"]) == wrap
            for n, _, _, wrap in events["rows"]
        ),
        "threshold and divide-by-five controls",
    )
    rank = docs["clockrank"]
    lo, hi = map(Fraction, rank["determinant"])
    require(
        rank["pins"]
        == {
            k + "/audit.json": PINS[k]
            for k in (
                "meanescape",
                "beatbalance",
                "jointbeat",
                "gapclock",
                "slowgravity",
            )
        }
        and 0 < lo < hi < Fraction(1, 10**15)
        and 7.7e6 < rank["inverse_inf"] < 7.8e6
        and len(rank["frequencies"]) == 5
        and all(
            abs(v - (2 * acos(0.5 + j / 32) - acos(-0.25 + j / 32))) < 1e-9
            for j, v in enumerate(rank["frequencies"], -2)
        )
        and [row[0] for row in rank["reads"]] == [64, 256, 1024]
        and all(
            abs(v - p) * n < 0.16
            for n, values, _ in rank["reads"]
            for v, p in zip(values, rank["frequencies"], strict=True)
        )
        and [row[0] for row in rank["exits"]] == [128, 512, 2048]
        and all(
            v is None if a == 0 else 0 < v <= 3 * h
            for h, line in rank["exits"]
            for a, v in zip(rank["shifts"], line, strict=True)
        ),
        "finite winding records, conditioning and guard checks",
    )
    joint = docs["jointbeat"]
    for name in ("joint_beat", "resonant_read"):
        require(
            sha256(
                (
                    ROOT / f"tools/atlas_tools/geodesic/encounter_studies/{name}.py"
                ).read_bytes()
            ).hexdigest()
            == joint["pins"][f"engine/{name}.py"],
            "joint beat and free read scripts",
        )
    emission, read = [
        pinned(
            ROOT / f"work/geodesic_lab/natural/{name}.json",
            joint["pins"][f"engine/{name}.json"],
        )
        for name in ("joint_beat", "resonant_read")
    ]
    shifted = joint["shifted"]
    require(
        all(
            joint["pins"][k + "/audit.json"] == PINS[k]
            for k in ("beatrecord", "clockfamily")
        )
        and joint["joint"] == len(emission["rows"]) == 18
        and joint["read"] == len(read["rows"]) == 48
        and joint["comparisons"] == 3480
        and joint["peak"] < 1e-12
        and joint["sign_errors"] == emission["max_sign_residual"]
        and abs(joint["angle"] - emission["coeff"][1][0]) < 1e-12
        and abs(joint["coefficient"] - emission["coeff"][1][1]) < 1e-12
        and joint["slope"] > 0
        and joint["cos_gap"] > 0
        and len(shifted) == 7
        and max(t[-1] for t in shifted) < 2.2e-5
        and shifted[1:3] == shifted[4:2:-1]
        and all(abs(shifted[j + 4][1] - 0.8 * shifted[j][1]) < 1e-8 for j in (1, 2)),
        "joint beat, reversed offset, unequal launch and independent scalar records",
    )
    record = docs["beatrecord"]
    pins = record["pins"]
    for name in ("resonant_cell", "resonant_gain"):
        require(
            sha256(
                (
                    ROOT / f"tools/atlas_tools/geodesic/encounter_studies/{name}.py"
                ).read_bytes()
            ).hexdigest()
            == pins[f"engine/{name}.py"],
            "resonant script",
        )
    base, rejected, full = [
        pinned(
            ROOT / f"work/geodesic_lab/natural/{name}.json", pins[f"engine/{name}.json"]
        )
        for name in ("resonant_cell", "resonant_gain", "resonant_gain_full")
    ]
    require(
        all(pins[k + "/audit.json"] == PINS[k] for k in ("beatbalance", "wavework"))
        and record["rows"] == len(base["rows"]) == 99
        and record["comparisons"] == 1584
        and max(record["complex_check"]) < 1e-7
        and record["linear_check"] < 1e-8
        and Fraction(record["kick_range"])
        == (Fraction(64, 15) ** 2 / 4 + Fraction(8, 225)) * 27 / 20
        and all(
            abs(a["feedback"] - b["feedback"] - 8 / 225) < 1e-12
            for a, b in zip(full["rows"], rejected["rows"], strict=True)
        )
        and record["late"]
        == [
            max(
                v["relative_norm_error"][-1]
                for t, v in zip(base["rows"], full["rows"], strict=True)
                if t["p"] == 0.25 and t["H"] == h
            )
            for h in (128, 256, 512)
        ]
        and record["late"][-1] > 0.29,
        "resonant tangent controls and fixed scaled kick range",
    )
    beat = docs["beatbalance"]
    require(
        beat["pins"]
        == {
            k + "/audit.json": PINS[k]
            for k in ("meanescape", "clockbalance", "cycleescape")
        }
        and beat["signed_slope"] == "-16/sqrt(15)"
        and len(beat["tests"]) == 20
        and all(
            err <= 6 / h
            and (
                gain == 0
                if kind == "identity"
                else gain > 1
                if kind == "simple" and a == 0
                else 0 < gain < 0.04
            )
            for h, kind, a, gain, err in beat["tests"]
        ),
        "quartet phase controls",
    )
    family = docs["clockfamily"]
    require(
        family["pins"]
        == {
            k + "/audit.json": PINS[k]
            for k in (
                "clockbalance",
                "wavebind",
                "slowgravity",
                "orbitclock",
                "massgroups",
                "crossfall",
            )
        }
        and family["widths"] == [3, 6, 9, 12, 15]
        and family["ratio"] == "3*sqrt(3)/pi"
        and len(family["records"]) == 18
        and len(family["plane"]) == 2,
        "calibrated clock preparations",
    )
    for hand, n, rest, first, box, triangle in family["records"]:
        angle = float(rest)
        slopes = [
            4 * sin(j * angle) ** 2 / (angle * sin(angle)) for j in range(1, 2 * n)
        ]
        require(
            hand in (-1, 1)
            and n in (3, 6, 12)
            and abs(slopes[0] - float(first)) < 1e-12
            and abs(sum(slopes[:n]) / n - float(box)) < 1e-12
            and abs(
                sum(min(j, 2 * n - j) * x for j, x in enumerate(slopes, 1)) / n**2
                - float(triangle)
            )
            < 1e-12,
            "planted adjacent phase reads",
        )
    for d, motion, field in family["plane"]:
        angle = acos(d * (3 + d) / 8)
        require(
            abs(float(motion) - 8 * d * sin(angle) / angle) < 1e-12
            and abs(float(field) - 2 / (angle * sin(angle))) < 1e-12,
            "principal temporal angle",
        )
    clocks = docs["clockbalance"]
    require(
        clocks["pins"]
        == {
            k + "/audit.json": PINS[k]
            for k in ("neutralcell", "meanescape", "cycleescape", "sourcebalance")
        }
        and clocks["matched"] == 9600
        and clocks["min_gap"] > 0.2
        and clocks["cone_faces"] == 32
        and len(clocks["frozen"]) == 45
        and all(
            abs(v - 2 / (acos(p + 2 * a) * sin(acos(p + 2 * a)))) < 1e-8
            for a, p, _, _, v in clocks["frozen"]
        ),
        "principal frozen readings and sampled signed triples",
    )
    balance = docs["sourcebalance"]
    require(
        balance["pins"]
        == {
            "commonimpulse/audit.json": BRANCH_PINS["commonimpulse"],
            "engine/wavework.json": docs["wavework"]["pins"]["engine/wavework.json"],
            **{k + "/audit.json": PINS[k] for k in ("crossfall", "chargefloor")},
        }
        and balance["windows"] == 4200
        and balance["max_error"] < 2e-17
        and balance["rank_rows"]
        == [[n, r, r * (r + 1) // 2, n - r - 1] for n in range(2, 8) for r in range(n)]
        and balance["shares"] == ["4/9", "5/9"]
        and balance["contrast"] == "81/25"
        and len(balance["counterexamples"]) == 3,
        "balanced response dimensions and triangular endpoints",
    )
    fall = docs["crossfall"]
    slab = pinned(ROOT / "work/geodesic_lab/natural/two_band.json", fall["trace"])
    require(
        fall["pins"] == {k: PINS[k] for k in ("cornerbind", "manyorbit", "chargefloor")}
        and sha256(
            (
                ROOT / "tools/atlas_tools/geodesic/encounter_studies/two_band.py"
            ).read_bytes()
        ).hexdigest()
        == fall["script"]
        and fall["centroid_rank"] == 3
        and fall["force_rank"] == 1
        and fall["weights"] == ["6", "6", "15/4", "15/4"]
        and fall["balanced"] == ["2", "sqrt(5)", "5/2", "5/4"]
        and fall["hand_fraction"] == "-sqrt(5)/4"
        and fall["trials"] == 2 * (len(slab["rows"]) + len(slab["joint"])) == 48
        and fall["max_slot_error"] < 1e-16
        and fall["max_response_error"] < 1e-8,
        "relative inertia, signed monopole balance and slab replication",
    )
    valley = docs["twovalley"]
    jets = valley["jets"]
    require(
        valley["pins"] == {k: PINS[k] for k in ("neutralcell", "wavework")}
        and valley["labels"] == [[1, 1], [1, -1], [-1, 1], [-1, -1]]
        and {(i, j) for i, j, v in valley["divisors"] if v != "0"}
        == {(i, j) for i in range(4) for j in range(4) if i != j}
        and [row[0] for row in jets] == [8, 16, 32, 64, 128]
        and all(
            13 < a[1] / b[1] < 19 and 13 < a[2] / b[2] < 19 and 3 < a[3] / b[3] < 5
            for a, b in pairwise(jets)
        ),
        "signed scalar harmonics and local residuals",
    )
    corner = docs["cornerbind"]
    require(
        corner["pins"] == {k: PINS[k] for k in ("twovalley", "wavebind")}
        and corner["hands"] == 4
        and corner["mass"] == "3/4"
        and corner["dilation"] == "1 - 4*K"
        and [a[0] for a in corner["comparisons"]] == ["n/(2*C)", "-n/(2*C)"]
        and corner["common_field_price"] == "h**3/(2*C)"
        and corner["charge_energy_limit"] == ["sqrt(5)", "5/2"],
        "separate rotating profiles and budgets",
    )
    cycles = docs["cycleescape"]
    rows = cycles["controls"]
    require(
        cycles["pins"]
        == {k + "/audit.json": PINS[k] for k in ("meanescape", "neutralcell")}
        and cycles["shape"] == [4, 4, 2]
        and cycles["dimension"] == 6 * 4 * 4 * 2
        and cycles["trace_square"] == "2k"
        and len(rows) == 24
        and {tuple(row[:5]) for row in rows}
        == {
            (nodal, hand, shift, period, 2**-power)
            for nodal, shift, period in [(1, 2, 2), (1, 0, 4), (1, 0, 12), (0, 0, 1)]
            for hand in (-1, 1)
            for power in (6, 9, 12)
        }
        and all(1.41 < gap < 2.04 and 0.5 < read < 0.51 for *_, gap, read in rows),
        "short relative return multipliers and scalar mean read",
    )
    escape = docs["meanescape"]
    panel = pinned(ROOT / "work/geodesic_lab/natural/slow_cell.json", escape["source"])
    trials = [run for case in panel["cases"] for run in case["runs"]]
    require(
        escape["pins"] == {"neutralcell/audit.json": PINS["neutralcell"]}
        and sha256(
            (
                ROOT / "tools/atlas_tools/geodesic/encounter_studies/slow_cell.py"
            ).read_bytes()
        ).hexdigest()
        == escape["script"]
        and len(trials) == escape["trials"] == 60
        and sum(len(row["trace"]) for row in trials) == escape["trace_samples"] == 1980
        and escape["periodic_control"] == [4, 4, 2, 4]
        and panel["conjugate_trace_error"] == 0
        and max(case["runs"][-1]["peak_common_errors"][0] for case in panel["cases"])
        < 0.00001505
        and panel["cases"][0]["runs"][-1]["exit"] is None,
        "dynamic mean controls, retained nonexit and periodic exception",
    )
    floor = docs["chargefloor"]
    sweep = pinned(
        ROOT / "work/geodesic_lab/natural/uniform_exit.json", floor["uniform"]
    )
    u = Fraction(6, 55)
    d = (Fraction(1, 4) + u) * (Fraction(1, 2) + u)
    d0 = Fraction(1, 8) + u / 4 - u * u
    alpha2, beta2 = 4 * (1 - d), 4 - 2 * (d + d0)
    require(
        floor["pins"]
        == {k + "/audit.json": PINS[k] for k in ("wavework", "wavebind", "pairorbit")}
        and floor["native"] == docs["wavework"]["pins"]["engine/wavework.json"]
        and sha256(
            (
                ROOT / "tools/atlas_tools/geodesic/encounter_studies/uniform_exit.py"
            ).read_bytes()
        ).hexdigest()
        == floor["script"]
        and floor["sections"] == 336
        and floor["charged"] == 192
        and Fraction(floor["alpha_squared"]) == alpha2
        and Fraction(floor["beta_squared"]) == beta2
        and floor["uniform_sections"]
        == [row["n"] for row in sweep["rows"]]
        == [41, 83, 165, 330, 660, 1321, 2641, 5283, 10565, 21131]
        and all(row["first_row"] == "numerator" for row in sweep["rows"]),
        "centered source, convexity and reduced exits",
    )
    for field, coef, width in [
        ("radius_bracket", alpha2, u),
        ("virial_box", beta2, u),
        ("quiet_box", beta2, u / 8 + u * u / 4),
    ]:
        lo, hi = map(float, floor[field])
        require(
            lo**3 < 48 * pi**3 * ((3 * coef) ** 0.5 - 3) / width < hi**3,
            "necessary periodic side in orbital radii",
        )
    static = docs["staticcell"]
    boxes = sorted({(Fraction(lo), Fraction(hi)) for _, _, lo, hi in static["events"]})
    require(
        static["pins"] == {"neutralcell/audit.json": PINS["neutralcell"]}
        and static["shape"] == [4, 2, 2]
        and static["B_eighths"] == list(range(-2, 5))
        and static["classes"] == [comb(7, 2), 2 * comb(8, 2)]
        and static["comparisons"] == comb(21, 2) + comb(56, 2) == 1750
        and static["crossing_pairs"] == len(static["events"]) == 352
        and static["distinct_means"] == len(boxes) == 72
        and static["fixed_mean_hits"] == [31, 0]
        and all(0 <= hi - lo < Fraction(2, 10**12) for lo, hi in boxes)
        and all(x[1] < y[0] for x, y in pairwise(boxes)),
        "disjoint static gap brackets and finite comparison count",
    )
    for example in static["controls"]:
        delta = Fraction(example["delta"])
        c1, c2 = map(Fraction, example["cosines"])
        a1, a2 = map(Fraction, example["powers"])
        require(
            2 * c1 * a1 == delta == -2 * c2 * a2
            and (a1 + a2) / 2 == Fraction(example["r2"]),
            "alternating static source",
        )
    neutral = docs["neutralcell"]
    lift = neutral["lift"]
    # Squared pattern has four cosine terms. Orthogonality gives the
    # correction variance without using the archived Fourier transform.
    c = 1 / 8
    dc, ax, ay, axy = [
        4 * c / (1 - c * c) ** 0.5 / (2 * c * c - 1 - f) for f in (1, 0.5, 0.625, 0.125)
    ]
    avg, spread = lift["D_amplitude_mean_std"]
    require(
        neutral["pins"]
        == {k + "/audit.json": PINS[k] for k in ("mixedexit", "wavework")}
        and neutral["trace_square"] == "8+2U"
        and sum(x["unordered_per_offset"] for x in neutral["triads"]) * 5 == 180905
        and all(
            divisor > 0.32 and ratio < 0.4
            for row in neutral["triads"]
            for _, divisor, ratio in row[
                "offset_minimum_divisor_maximum_same_sign_ratio"
            ]
        )
        and lift["sections"] == 24
        and lift["shape"] == [4, 3, 4]
        and abs(dc - avg) < 5e-10
        and abs((ax * ax + (ay * ay + axy * axy) / 2) ** 0.5 - spread) < 5e-10
        and 0.248 < lift["ratio_bounds"][0] < lift["ratio_bounds"][1] < 0.254,
        "signed triad checks and oscillatory mean and spatial lift residuals",
    )
    groups = docs["massgroups"]
    runs = pinned(
        ROOT / "work/geodesic_lab/natural/newton_groups.json",
        groups["pins"]["engine/newton_groups.json"],
    )["trials"]
    require(
        groups["pins"]["manyorbit/audit.json"] == PINS["manyorbit"]
        and sha256(
            (
                ROOT / "tools/atlas_tools/geodesic/encounter_studies/newton_groups.py"
            ).read_bytes()
        ).hexdigest()
        == groups["pins"]["engine/newton_groups.py"]
        and groups["jacobi"] == 2**18
        and len(runs) == 6
        and Fraction(groups["target"]) == Fraction(7, 6)
        and groups["controls"]
        == [
            [
                row["d"],
                row["triple"]["max_relative_vector_error"],
                row["triple"]["subtracted"],
                row["triple"]["r_over_d"],
            ]
            for row in runs[1::2]
        ]
        and all(
            abs(row["measured_difference"] - row["triple"]["subtracted"]) < 6e-11
            for row in runs[1::2]
        )
        and all(
            0.2 < y[1] / x[1] < 0.27 and 0.22 < (y[2] - 7 / 6) / (x[2] - 7 / 6) < 0.26
            for x, y in zip(groups["controls"], groups["controls"][1:])
        ),
        "separate Newton controls and measured versus analytic doublet subtraction",
    )
    many = docs["manyorbit"]
    require(
        many["pins"]
        == {k + "/audit.json": PINS[k] for k in ("orbitclock", "pairorbit")}
        and many["leakage"] == 12
        and many["unequal"] == [9 * (2**p - 1) for p in (3, 6, 12)],
        "equal-mass cancellation and unequal-profile failure of that estimate",
    )
    clock = docs["orbitclock"]
    require(
        clock["pins"] == {"pairorbit/audit.json": PINS["pairorbit"]}
        and clock["rank"] == [2, 3]
        and abs(clock["value"] - 3 * 3**0.5 / pi) < 1e-14
        and len(clock["errors"]) == 4
        and all(0 < y < 0.26 * x for x, y in zip(clock["errors"], clock["errors"][1:])),
        "convective phase control and calibrated orbital ratio",
    )
    # Subtract the second-circle row. A nonzero first minor survives at e=0.
    for ecc in (0, 1 / 13, 3 / 5):
        a, b = (pi / (pi + sign * 2 * ecc) for sign in (-1, 1))
        det = (2 * a - 1.5) * (4 * b - 2) - (2 * b - 1.5) * (4 * a - 2)
        require(
            abs(det - 8 * pi * ecc / (pi**2 - 4 * ecc**2)) < 1e-13
            and (det > 0) == (ecc > 0)
            and 2 * a - 1.5 > 0,
            "orbital read rank including circular degeneracy",
        )
    orbit = docs["pairorbit"]
    # Per-body acceleration at radius one for unit envelope mass.
    acceleration = (2 / (pi * (3**0.5 / 2))) / (4 * (4 * 3**0.5))
    period_squared = 4 * pi**2 / acceleration
    require(
        orbit["pins"] == {"slowgravity/audit.json": PINS["slowgravity"]}
        and orbit["stress"] == 3
        and orbit["controls"] == 3 * 6 * 2
        and orbit["attraction"] == "1/(3*pi)"
        and orbit["period"] == "48*pi**3"
        and abs(period_squared / pi**3 - 48) < 1e-12
        and abs(period_squared / (2 * pi) ** 3 - 6) < 1e-12,
        "orbital stress controls and radius versus separation calibration",
    )
    mixed = docs["mixedexit"]
    radius = Fraction(mixed["r"])
    width = Fraction(mixed["cone"])
    rate = Fraction(28, 10)
    error = 720 * radius + Fraction(1, 10)
    # The phase slot is driven by the whole mean, not just a secondary slot.
    mean_bound = 2 + 2 * Fraction(16, 100)
    phase_drift = 2 * mean_bound / (20 * Fraction(94, 100))
    require(
        mixed["pins"] == {"wavebulk/audit.json": PINS["wavebulk"]}
        and radius == Fraction(1, 1000)
        and width == Fraction(3, 5)
        and max(map(Fraction, mixed["osc"])) < 20
        and max(map(Fraction, mixed["errors"])) < 70
        and Fraction(mixed["conjugated"]) < 720
        and rate**2 < Fraction(128, 15)
        and phase_drift < Fraction(1, 4)
        and phase_drift + error < width * (rate - error)
        and Fraction(mixed["scalar_floor"]) > Fraction(15, 100),
        "two-pattern normal form and growing cone including phase drift",
    )
    bulk = docs["wavebulk"]
    rail = Fraction(6, 55)
    value, inc = 10**14, 0
    for step in range(1, 1682):
        inc += value // 10000
        value += inc
        if value > 10**21:
            break
    require(
        bulk["pins"] == {"wavework/audit.json": PINS["wavework"]}
        and bulk["steps"] == 33
        and Fraction(bulk["smallest_gradient"])
        == 8 * (1 - 2 * rail)
        == Fraction(344, 55)
        and (1 + 4 * rail) / 3 == Fraction(79, 165)
        and step == bulk["comparison_exit"] == 1681
        and value - inc <= 10**21 < value
        and [
            (
                Fraction(row["F"]),
                Fraction(row["sine_squared"]),
                int(row["gradient_ratio"]),
                Fraction(row["mass"]) * 10**6,
            )
            for row in bulk["neutral"]
        ]
        == [
            (0, Fraction(15, 16), 8, 2),
            (-Fraction(1, 32), Fraction(231, 256), 7, 2),
            (0, 1, 8, 1),
        ],
        "extended neutral modes, limiting spectral price and uniform offset comparison",
    )
    gap = docs["gapclock"]
    lower, upper = map(Fraction, gap["ratio"])
    tuned = 3 * 3**0.5 / (8 * pi)
    curvature = 3 / (4 * pi)
    fourth = -curvature + 3 * curvature**2 * (3 / pi - 1 / 3**0.5)
    require(
        gap["pins"] == {"slowgravity/audit.json": PINS["slowgravity"]}
        and Fraction(60459, 100000) < lower < upper < Fraction(60460, 100000)
        and abs(float(lower) - pi / (3 * 3**0.5)) < 1e-14
        and all(abs(x - tuned) < 1e-14 for x in gap["tuned"])
        and all(
            abs(float(Fraction(weight)) / tuned - value) < 1e-14
            for weight, *bounds in gap["controls"]
            for value in bounds
        )
        and gap["controls"][1][2] < 1 < gap["controls"][2][1]
        and fourth < Fraction(gap["fourth_upper"]) == Fraction(-17, 100),
        "calibrated phase curvature, bracketing controls and tuned fourth derivative",
    )
    kicks = docs["kickratio"]
    ax, ay, az = map(Fraction, kicks["bonds"])
    uniform, defect, reverse = kicks["controls"]
    charge = Fraction(1383, 3125000000000000)
    require(
        kicks["pins"] == {"slowgravity/audit.json": PINS["slowgravity"]}
        and len({ax, ay, az}) == 3
        and min(ax, ay, az) > 0
        and list(map(Fraction, uniform["v"]))
        == [-3 * ax / (40 * charge), 5 * ay / (104 * charge), 0]
        and Fraction(uniform["cost"]) == Fraction(3, 20) * (ax / 5 + ay / 13)
        and Fraction(defect["cost"]) - Fraction(defect["floor"])
        > (ax + ay + az) / 10**7
        and not any(map(Fraction, reverse["v"]))
        and Fraction(reverse["cost"]) == Fraction(3, 10) * (ax + ay + az)
        and kicks["slopes"] == [-4, 9 - 3 + 4 + 1, 9 + 3 + 1, 13 - 11],
        "phase-only first displacement, nonoptimal controls and harmonic curvature",
    )
    slow = docs["slowgravity"]
    require(
        slow["pins"] == {k + "/audit.json": PINS[k] for k in ("wavework", "wavebind")}
        and slow["twisted"] == 7 * 49 * 2
        and slow["max_error"] < 1e-18
        and slow["max_change"] > 1e-5
        and slow["mass_per_norm"] == 6
        and Fraction(slow["response"]) == Fraction(1, 3)
        and abs(slow["metric"] - 3**0.5 / pi) < 1e-12
        and abs(slow["ratio"] - 3 * 3**0.5 / pi) < 1e-12
        and slow["binding"] == 9 + 3 + 1,
        "symmetric boost algebra, clock mismatch and binding slope",
    )
    binding = docs["wavebind"]
    cap = Fraction(binding["ball"])
    require(
        binding["pins"] == {"wavework/audit.json": PINS["wavework"]}
        and cap == Fraction(1, 10**10)
        and Fraction(1, 2) - 3 * cap > Fraction(49, 100)
        and Fraction(binding["limit"])
        == Fraction(1, 2) / (2 * (1 - Fraction(1, 2) ** 2))
        and 3**0.5 * pi < 6,
        "small carrier cap and limiting static source ratio",
    )
    work = docs["wavework"]
    native_work = pinned(
        ROOT / "work/geodesic_lab/natural/wavework.json",
        work["pins"]["engine/wavework.json"],
    )
    graph = native_work["graph"]
    trials = native_work["tests"]
    require(
        sha256(
            (
                ROOT / "tools/atlas_tools/geodesic/encounter_studies/wavework.py"
            ).read_bytes()
        ).hexdigest()
        == work["pins"]["engine/wavework.py"]
        and graph["species"] == 112
        and graph["terms"] == 1288
        and graph["audit"]["passed"]
        and work["sites"] == 7 * 48 * 125
        and len(trials) == len(work["errors"]) == 7
        and all(
            len(t["rows"]) == 49
            and t["raw_min"] > 0
            and max(t["peak"]) < 1e-14
            and max(t["drift"].values()) < 9e-18
            and max(work["errors"][t["name"]]) < 1e-14
            for t in trials
        )
        and trials[-1]["name"] == "mixed"
        and trials[-1]["work_range"] == work["mixed"]
        and work["mixed"][0] < -3.42e-8
        and work["mixed"][1] > 1.73e-8
        and (2e-8) ** 0.5 + 40 * 2e-8 < 0.001
        and 1.002e-8 / 0.988 < 2e-8,
        "reciprocal graph, work signs, section guard and local balances",
    )
    wake = docs["heatwake"]
    require(
        wake["pins"] == {"sourceclock/audit.json": PINS["sourceclock"]}
        and [r for r, _, _ in wake["axis"]] == [2, 4, 8, 16, 32]
        and wake["axis"][-1] == [32, 649545817274, 0]
        and [n for n, _, _ in wake["stock"]] == [16, 32, 64, 128, 192]
        and all(0 < moving < fixed for _, fixed, moving in wake["stock"])
        and wake["asymptotic"] == round(4 / pi, 6)
        and wake["log_quotients"]
        == [
            round((wake["stock"][i][2] - wake["stock"][i - 1][2]) / 1e12 / log1p(1), 6)
            for i in range(1, 4)
        ]
        and min(wake["log_quotients"]) > wake["asymptotic"],
        "prescribed heat path, floored axial observations and finite doubling slopes",
    )
    path_test = docs["clockpath"]
    require(
        path_test["pins"]
        == {k + "/audit.json": PINS[k] for k in ("sourceclock", "pulsedelay")}
        and path_test["spectral"] == 40
        and len(path_test["carrier"]) == 5
        and all(
            abs(omega - acos((3 + cos(k)) / 4) / 2) < 1e-9
            and abs(speed - sin(k) / (8 * sin(2 * omega))) < 2e-9
            and abs(ratio - pi * sin(omega) / (2 * omega)) < 1e-9
            for k, omega, speed, ratio in path_test["carrier"]
        )
        and abs(path_test["J"] - 1.0933089425) < 1e-9
        and float(path_test["gamma"][0])
        < pi / 2 - 1
        < float(path_test["gamma"][1])
        < Fraction(path_test["cassini"][0])
        < Fraction(path_test["cassini"][1]),
        "weak flight coefficients and conditional metric interval",
    )
    clocks = docs["sourceclock"]
    native_clock = pinned(
        ROOT / "work/geodesic_lab/natural/scalar_clock.json",
        clocks["pins"]["engine/scalar_clock.json"],
    )
    wire = native_clock["graph"]
    require(
        sha256(
            (
                ROOT / "tools/atlas_tools/geodesic/encounter_studies/scalar_clock.py"
            ).read_bytes()
        ).hexdigest()
        == clocks["pins"]["engine/scalar_clock.py"]
        and wire["audit"]["passed"]
        and wire["sha"] == clocks["csr"]
        and wire["species"] == clocks["species"] == 207
        and wire["terms"] == 3079
        and len(native_clock["tests"]) == 8
        and clocks["probes"] == 686
        and clocks["sections"] == 48
        and all(
            len(case["rows"]) == 49 and max(case["raw_max"]) < 7e-16
            for case in native_clock["tests"]
        )
        and [clocks["prefix"][k][0] for k in ("small", "two", "square")] == [6, 4, 5]
        and 4 * 3**0.5 * pi < 22
        and Fraction(44, 900) < Fraction(6, 55),
        "scalar clock graph, heat guard and periodic image controls",
    )
    timing = docs["pulsedelay"]
    require(
        timing["pins"]
        == {k + "/audit.json": PINS[k] for k in ("restsignal", "lateband")}
        and timing["ranks"] == [4, 3, 1]
        and Fraction(timing["det"]) == Fraction(81, 536870912000)
        and [r[0] for r in timing["fit"]] == [16, 64, 256, 1024]
        and all(
            abs(delay - 1) < 2 / scale**1.5 and 0 <= displacement < 1 / scale**1.5
            for scale, delay, displacement in timing["fit"]
        ),
        "local timing ranks and planted bias, separate from global smooth fit",
    )
    rest = docs["restsignal"]
    late = docs["lateband"]
    modes = pinned(ROOT / "work/geodesic_lab/natural/flag_limit.json", rest["limit"])
    require(
        rest["pins"]
        == {
            k + "/audit.json": PINS[k]
            for k in (
                "compactloop",
                "portsettle",
                "turnescape",
                "farcone",
                "roughzero",
                "materialcone",
            )
        }
        and (rest["rank"], rest["insertions"], rest["derivatives"], len(rest["abel"]))
        == (12, 6, 3, 7)
        and rest["single_edge_pi2"] == ["1/24", "1/72", "1/36"]
        and rest["train_pi"] == "1/768"
        and rest["modal_count"] == len(modes["rows"]) == 6
        and all(
            max(r["max_vector_error"], abs(r["mean"] - r["limit_quadrature"]))
            < 8 / r["scale"]
            for r in modes["rows"]
        ),
        "finite source moments and prescribed modal controls",
    )
    require(
        late["pins"]
        == {
            k: PINS[k]
            for k in ("restsignal", "cyclecapture", "turnescape", "portsettle")
        }
        and late["forced"]
        and late["density"]
        and late["residue"] == "1/13"
        and late["primitive"] == ["-1/13", "1/4"]
        and len(late["metrics"]) == 8
        and all(
            Fraction(det)
            == length * (1 + Fraction(k) ** 2 / 4) * (2 + Fraction(k) ** 2) - 1
            for length, k, det in late["metrics"]
        ),
        "late band planted resolvents and cycle metric determinants",
    )
    layout = docs["layoutcost"]
    block = layout["block"]
    require(
        layout["pins"]
        == {
            k + "/audit.json": PINS[k]
            for k in ("materialcone", "contestfield", "freearrows", "aperturebound")
        }
        and layout["scores"] == docs["contestfield"]["pins"]["engine/contender.json"]
        and layout["tested"] == 7 * 125
        and layout["changed"] == 6 * 125
        and 0
        < Fraction(layout["max_swap"])
        <= Fraction(layout["swap_ceiling"])
        == 16 * Fraction(9, 10) ** 2
        and block == 2**14
        and layout["colors"] == 64
        and layout["gap_exponent"] == -1200
        and layout["bad_log2_upper"] == -1024
        and (3 * block + 2) ** 3
        * (Fraction(1890, 2**1200) + 2 * Fraction(5, 6) ** (block // 2 - 1))
        < Fraction(1, 2**1024)
        and 144**128 < 2**1024
        and layout["power_exponents"] == ["-1/2", "-1/5", "-1/10", "-1/5"],
        "static selector edit costs, coarse covering and stored contender comparisons",
    )
    material = docs["materialcone"]
    sheet = pinned(
        ROOT / "work/geodesic_lab/natural/flag_sheet.json", material["engine_sheet"]
    )
    require(
        material["pins"]
        == {
            k + "/audit.json": PINS[k]
            for k in (
                "aperturebound",
                "compactloop",
                "triggerport",
                "freearrows",
                "portsettle",
            )
        }
        and material["hole"] == [0, -2]
        and material["rotations"] == 4
        and material["modal_checks"] == len(sheet["rows"]) == 8
        and all(
            row["rank"] == 41
            and max(row["amplitude_error"], row["residual"], row["flux_error"]) < 1e-11
            for row in sheet["rows"]
        )
        and len(material["strips"]) == 23,
        "plane hole, static angle and separate idle modal controls",
    )
    harmonic = Fraction(0)
    for d, (pitch, vertical, horizontal, total) in enumerate(material["strips"], 1):
        harmonic += Fraction(1, d)
        require(
            d == pitch
            and Fraction(vertical) == d * d * (harmonic - 1)
            and Fraction(horizontal)
            == Fraction(d * d, 6) * (2 * harmonic - 1 - Fraction(1, d))
            and 0 < Fraction(total) <= 100 * d * d * harmonic,
            "weighted transverse strip costs",
        )
    aperture = docs["aperturebound"]
    rho2 = (Fraction(16, 11) + 32 * Fraction(6, 55) ** 2) / (16 * 2**20)
    floor = 1 / (1 + Fraction(77725, 255552) * Fraction(6, 7) ** 4)
    require(
        aperture["pins"]
        == {
            k + "/audit.json": PINS[k]
            for k in ("roughzero", "bulkflux", "triggerport", "freearrows")
        }
        and Fraction(aperture["activation_squared"])
        == Fraction(docs["roughzero"]["rho_squared"])
        == rho2
        == Fraction(347, 3171942400)
        and Fraction(aperture["moving_floor"])
        == Fraction(docs["bulkflux"]["moving_floor"])
        == floor
        > Fraction(85898, 100000)
        and Fraction(aperture["cost_fraction_at_cap"]) == 10000 * rho2
        and aperture["port_checks"] == 7 * 3 * 3
        and aperture["isolated_cost_ratio"]
        == [str((1 + Fraction(1, 10**k)) ** 2) for k in (1, 4, 12, 30)],
        "resolved port onset and packet controls",
    )
    rough = docs["roughzero"]
    edge = pinned(
        ROOT / "work/geodesic_lab/natural/edge_speed.json",
        "a8d28ca33e1279b3a41c81976f0a2c26e66b936b08069b6f25f30f4828f0ed7f",
    )
    require(
        rough["edge"] == edge["front_bounds"][0]
        and len(edge["tests"]) == 24
        and all(
            0.10634 < lo <= hi < 0.29385 and err < 1e-14
            for _, _, lo, hi, _, err in edge["tests"]
        ),
        "front blocks from six directions",
    )
    require(
        Fraction(rough["speed_squared"])
        == Fraction(5, 16)
        < Fraction(edge["speed_upper"]) ** 2
        and edge["idle"] == "x^17 (x²-1)^6",
        "stored position correction versus first bound",
    )
    require(
        rough["pins"]
        == {
            k + "/audit.json": PINS[k] if k != "groundmotion" else GROUND_PINS[k]
            for k in (
                "farcone",
                "triggerport",
                "fieldbirth",
                "assemblyflow",
                "groundmotion",
            )
        }
        and (rough["sites"], rough["channels"], rough["minus_taps"])
        == (13**3, 28, 7287),
        "alternating impulse inputs",
    )
    tau = Fraction(1, 2**20)
    rho2 = tau * (Fraction(16, 11) + 32 * Fraction(6, 55) ** 2) / 16
    amp = Fraction(1, 2000)
    h = tau * (amp**2 / rho2 - 1)
    y = h / (2 + 4 * h)
    c = (1 - y * y) / (1 + y * y)
    s = 2 * y / (1 + y * y)
    require(
        Fraction(rough["rho_squared"]) == rho2
        and Fraction(rough["trigger"]) == h > 0
        and Fraction(rough["counterdet"]) == c * (1 - s - c) * amp**2 < 0
        and (1 - s) / c == (2 + 3 * h) / (2 + 5 * h)
        and 6 * tau < 1
        and s < Fraction(8, 17) < Fraction(1, 2),
        "silent visits and one-port control",
    )
    far = docs["farcone"]
    inputs = far["pins"]
    require(
        inputs
        == {
            **{
                k + "/audit.json": PINS[k]
                for k in (
                    "slideprice",
                    "fluxstock",
                    "portsettle",
                    "fieldbirth",
                    "assemblyflow",
                )
            },
            "engine/far_cone.json": "04c5014d60eac86376da7c2f4b51d429f633ec2c83980e8cfd8fb0f61e4ab206",
            "engine/four_reads.json": "3abf8d1af87cda46149ba16eadd244621fe1fc551b69b4f89610c01598f0db05",
        },
        "far cone sources",
    )
    panel, four = (
        pinned(ROOT / "work/geodesic_lab/natural" / name, inputs["engine/" + name])
        for name in ("far_cone.json", "four_reads.json")
    )
    require(
        far["free_factors"] == [8, 8, 2, 4]
        and far["uniform_factors"] == [7, 8, 1, 3]
        and len(far["symbol_samples"]) == 6
        and far["trace_linear_upper"] == 80
        and 36**2 * 3 * 100**2 < 20**2 * 314**2,
        "angular and trace controls",
    )
    require(
        four["frobenius_squared"] == far["squared_kernel_frobenius"][1::2]
        and four["first_nonpositive_pivot"] == [111, None]
        and four["dimension"] == 112
        and four["average_sup_bracket_millionths"]
        == far["average_bracket_millionths"]
        == [288888, 288889]
        and Fraction(far["four_read_min_upper"]) > Fraction(288889, 10**6),
        "independent four-point tests",
    )
    require(
        panel["rank"] == [2 * n + 1 for n in panel["N"]]
        and panel["rank"][-1] == 129
        and panel["symbol_error"] < 1e-12
        and Fraction(far["line_limit"]) == Fraction(3, 5),
        "finite signed times",
    )
    for domain in ("wedge", "line"):
        require(panel[domain]["precision_delta"] < 1e-13, "projection precision")
        for target, vals in panel[domain]["squared"].items():
            upper = 1 if domain == "wedge" else 0.6 + 0.4 * 9.0 ** (-int(target))
            require(
                len(vals) == len(panel["N"])
                and vals == sorted(vals)
                and 0 <= vals[0] <= vals[-1] <= upper + 1e-12,
                "finite projection nesting",
            )
    slide = docs["slideprice"]
    real = slide["real"]
    require(
        slide["pins"]
        == {
            "groundmotion": GROUND_PINS["groundmotion"],
            "finitekick": PINS["finitekick"],
        }
        and real["seed"] == "4/5"
        and real["live"] == [47, 91]
        and (real["warm"], real["end"], real["bits"]) == (600, 5700, 1300)
        and Fraction(real["both_offblocks"]) == Fraction(4, 10**7)
        and real["product_upper"] * 121 * Fraction(real["kick"]) + Fraction(242, 10**28)
        < Fraction(5, 10**12)
        and Fraction(242, 10**22)
        < (1 - Fraction(real["contraction"])) * Fraction(1, 10**14),
        "D1 finite approach and terminal residual",
    )
    lo, hi = map(Fraction, real["isolated"])
    require(
        Fraction(".999988") == lo < hi == Fraction(".999989")
        and real["half_still_above"] == 57000
        and 1 - 1000 * (1 - lo) > 0
        and 2 * (1 - 1000 * (1 - lo)) ** 57 > 1,
        "slow mode lower bound in 57 blocks",
    )
    binary = slide["binary64"]
    coast = pinned(ROOT / "work/geodesic_lab/natural/coast_d1.json", binary["sha"])
    rows = coast["rows"]
    require(
        binary["sha"]
        == "2e8fcc3f0f50df92a2db9c9f892aaaae15b8149b9fe906a07f721c1ad83b52dc"
        and binary["offsets"]
        == [r["integer_offset"] for r in rows]
        == [0, 0, 1, 1, 1, 1, 2]
        and binary["periods"] == [r["period"] for r in rows] == [2, 1, 2, 2, 1, 1, 2]
        and all(r["translated_control_sup"] < 8e-12 for r in rows[1:])
        and all(not r["bulk"] for r in coast["open"]),
        "D1 binary64 evidence and separate open control",
    )
    finite = docs["finitekick"]
    require(
        finite["pins"]
        == {
            k + "/audit.json": PINS[k]
            for k in ("turnweight", "quietkick", "compactkick")
        }
        and finite["rank"] == 3
        and Fraction(finite["gram_det"]) == Fraction(16, 3) ** 3
        and Fraction(finite["kinetic_factor"]) == Fraction(16, 3) / 2
        and finite["constant_preserved"] is True,
        "angular flip and shell constant control",
    )
    # Extend the diagonal plant to a symmetric rest Hessian with mixed entries.
    # Take t=e_i/2 and (e_i+e_j)/2, filling unused norm with the even mode.
    factor = Fraction(finite["kinetic_factor"])
    matrix = ((4, -1, 1), (-1, 5, 2), (1, 2, 6))

    def work(indices):
        return factor * sum(matrix[i][j] for i in indices for j in indices) / 4

    diag = [work([i]) for i in range(3)]
    require(
        all(4 * diag[i] / factor == matrix[i][i] for i in range(3))
        and all(
            2 * (work([i, j]) - diag[i] - diag[j]) / factor == matrix[i][j]
            for i, j in combinations(range(3), 2)
        ),
        "six fixed-norm work readings including off-diagonal terms",
    )
    compact = docs["compactkick"]
    require(
        compact["pins"]
        == {
            k + "/audit.json": PINS[k]
            for k in ("quietkick", "entryangle", "turnweight")
        }
        and (compact["restriction_rows"], compact["restriction_rank"]) == (3, 2),
        "compact kick inputs",
    )
    # Test the joint columns directly over F101 (i maps to 10).
    # The second orbit has a stabilizer, so count distinct points too.
    from itertools import permutations

    for tail, count, receipt in zip(
        ((12, 5, 13), (4, 3, 5)), (48, 24), compact["orbits"], strict=True
    ):
        angles = ((3, 4, 5), (4, 3, 5), tail)
        cx, cy, cz = (Fraction(c, d) for c, _, d in angles)
        a = (cx + cy + cz) / 3
        b = (cx * cy + cy * cz + cz * cx) / 3
        rows = set()
        for pm in permutations(angles):
            for signs in product((-1, 1), repeat=3):
                sine = [
                    s * q * pow(d, -1, 101) % 101 for (_, q, d), s in zip(pm, signs)
                ]
                x, y, _ = [
                    (c * pow(d, -1, 101) - 10 * t) % 101
                    for (c, _, d), t in zip(pm, sine)
                ]
                rows.add(
                    tuple(i * j % 101 for i in (1, *sine) for j in (1, x, x * y, y))
                )
        pivots = {}
        for row in sorted(rows):
            for i in range(16):
                if not row[i]:
                    continue
                if i not in pivots:
                    pivots[i] = [v * pow(row[i], -1, 101) % 101 for v in row]
                    break
                row = tuple((v - row[i] * u) % 101 for v, u in zip(row, pivots[i]))
        require(
            len(rows) == count
            and len(pivots) == 16
            and receipt == [48, str(((1 + b) ** 2 - 4 * a * a) * (1 - b) ** 2), 12],
            "compact orbit rank",
        )
    kick = docs["quietkick"]
    require(
        kick["pins"]
        == {
            **{
                k + "/audit.json": PINS[k]
                for k in (
                    "turnweight",
                    "turnmoment",
                    "cyclecapture",
                    "entryangle",
                    "fluxstock",
                )
            },
            "engine/port_shell.json": "77152cefed5f30ab422c3bd78cfbd7280d22f5b7ccbbd93d9d6fb4fdc5a46e9d",
            "engine/port_shell.py": "14a51824253aca881b83705c62c537e537032adbd6d51c7828dbe510610217ae",
        },
        "quiet kick inputs",
    )
    shell = pinned(
        ROOT / "work/geodesic_lab/natural/port_shell.json",
        kick["pins"]["engine/port_shell.json"],
    )
    require(
        sha256(
            (
                ROOT / "tools/atlas_tools/geodesic/encounter_studies/port_shell.py"
            ).read_bytes()
        ).hexdigest()
        == kick["pins"]["engine/port_shell.py"]
        and kick["rows"] == 32
        and kick["ranks"] == [12, 4]
        and kick["rest"] == ["1/2"] * 6
        and kick["stencils"] == [12] * 3
        and shell["rows"] == 24
        and shell["rank"] == kick["full"] == 16
        and shell["determinant"] == kick["plant_det"]
        and int(kick["plant_det"]) != 0
        and shell["error"] < 1e-14
        and shell["leak"] < 1e-12,
        "two shifted angular samples",
    )
    gram = shell["gram"]
    det = sum(
        gram[0][i]
        * (
            gram[1][(i + 1) % 3] * gram[2][(i + 2) % 3]
            - gram[1][(i + 2) % 3] * gram[2][(i + 1) % 3]
        )
        for i in range(3)
    )
    require(
        abs(det - Fraction(kick["gram_det"])) < 1e-12 and det > 0,
        "projected velocity Gram",
    )
    moment = docs["turnmoment"]
    require(
        moment["pins"]
        == {
            k + "/audit.json": PINS[k]
            for k in (
                "turnweight",
                "waveprice",
                "birthprice",
                "coldtriad",
                "pricedflow",
            )
        },
        "turn moment inputs",
    )
    require(
        moment["axis_rank"] == 12
        and moment["reflection"] == [-1] * 3
        and Fraction(moment["cos"]) == Fraction(3, 4)
        and 1 / (16 * (1 - Fraction(moment["cos"]) ** 2))
        == Fraction(moment["velocity_squared"])
        == Fraction(1, 7),
        "reflected moving axis",
    )
    verify_turnweight(docs["turnweight"])
    verify_bulkflux(docs["bulkflux"])
    verify_bulkprice(docs["bulkprice"])
    verify_birthprice(docs)
    verify_cubeprice(docs)
    verify_assemblyflow(docs)
    verify_pricedflow(docs["pricedflow"])
    verify_rawprice(docs["rawprice"])
    verify_drivenprice(docs)
    verify_coldcontact(docs)
    verify_cold(docs)
    verify_wait(docs)
    verify_triad(docs)
    verify_passive(docs)
    verify_loopratio(docs)
    verify_contactline(docs)
    verify_capacity(docs)
    verify_order(docs)
    verify_detector(docs)
    verify_magnetic(docs)
    verify_range(docs)
    verify_local(docs)
    verify_compact(docs)
    verify_rawcurrent(docs)
    verify_contest(docs, traces)
    verify_flux(docs, traces)
    verify_escape(docs, traces)
    verify_cycles(docs, traces)
    verify_ports(docs, traces)
    verify_marker(docs, traces)
    verify_readpole(docs["readpole"])
    verify_filter(docs["filterlaw"], traces)
    memory = docs["memorysize"]
    require(
        memory["moment_order"] == 4
        and memory["visible_low"] == 5
        and memory["first_other"] == 7
        and memory["all_rays_identity"],
        "Hankel scope",
    )
    # Split into two transverse scalar cosines (rank two each) and a
    # longitudinal scalar. Its even-index Hankel block has entries 1,m,m,|k|²m.
    require(
        memory["rays"] == [[1, 0, 0], [1, 1, 0], [1, 1, 1], [2, -3, 6]],
        "momentum panel",
    )
    for ray, panel in zip(memory["rays"], memory["predictors"], strict=True):
        q = sum(v * v for v in ray)
        for twice_weight, row in zip((2, 1, 0), panel, strict=True):
            twice_m = (2 - twice_weight) * q
            det4 = twice_m * (2 * q - twice_m)
            rank = 4 + 1 + int(det4 != 0) + int(twice_m != 0)
            require(row == [int(twice_weight != 0), rank], "Hankel control")
    base = traces["allways_native.json"]
    require(
        base["audit"]["flat_hash"] == base["audit"]["lattice_hash"]
        and base["audit"]["flat_rows"]["passed"],
        "flat agreement",
    )
    require(
        base["audit"]["lattice"]["passed"]
        and max(
            max(r["scalar_error"], r["wave_error"])
            for label in ("equal", "x", "y", "z")
            for r in base["runs"][label]
        )
        < 2e-16,
        "axial controls",
    )
    for label in ("raw_equal", "raw_blank"):
        end = base["runs"][label][-1]
        require(
            end["mean_error"] < 1e-12
            and end["ref_error"] < 1e-12
            and end["wave_error"] > 1e-8,
            "raw persistence",
        )
    banks = traces["allways_banks.json"]["results"]
    for key, n in (("acoustic", 52), ("curl", 40)):
        bank = banks[key]
        require(bank["n"] == n and bank["audit"]["passed"], "bank audit")
        angle = 2 * pi / 7
        for i, axis in enumerate("xyz"):
            for j, pair in enumerate(bank["runs"][axis][3]["axes"]):
                expected = (
                    (1 - 0.5 * sin(angle) ** 2 if i == j else 1)
                    if n == 52
                    else (1 if i == j else cos(angle))
                )
                require(abs(complex(*pair) - expected) < 1e-12, "strobe")
    wedge = traces["allways_wedge.json"]
    require(
        wedge["audit"]["passed"] and wedge["audit"]["metrics"]["n_coords"] == 78 * 125,
        "wedge audit",
    )
    # Sum the two axial branches by the real Chebyshev recurrence.
    f = (3 + cos(2 * pi / 5)) / 4
    g = (4 * f - 2) / (1 + f)
    errors = []
    for i, axis in enumerate("xyz"):
        v, w = 1, f
        for t, row in enumerate(wedge["runs"][axis]):
            require(
                row["t"] == t
                and row["low"] > 0
                and max(abs(stock - 0.0016) for stock in row["stock"]) < 1e-12,
                "paired stocks",
            )
            for j in range(3):
                sign = (-1) ** t
                pred = (
                    (g * v + (1 - g) * sign, g + (1 - g) * sign * v)
                    if i == j
                    else (1, v)
                )
                for b, goal in enumerate(pred):
                    errors.append(
                        abs(
                            complex(row["axis_real"][j][b], row["axis_imag"][j][b])
                            - goal
                        )
                    )
            v, w = w, 2 * f * w - v
    require(
        len(errors) == docs["samesignal"]["axes"] == 234 and max(errors) < 3e-14,
        "axial harmonics",
    )
    bounds = docs["basincover"]
    require(
        bounds["offsets"] == 65
        and all(
            len(row) == 16 and row[-1] < 4500000000
            for row in bounds["unfolded_rows_e10"]
        ),
        "unfolded contraction",
    )
    # On the false face solution b=a=1 the body matrix is I + 11ᵀ.
    # A transverse superposition with speeds 1 and 1/2 fails fourth closure.
    field = docs["fieldchoice2"]
    require(
        field["rank_free"] == [3, 2, 1, 1, 0]
        and field["body_det_wrong"] == 4
        and field["closure_defect"] == "9/64",
        "polar controls",
    )


def register(add, hashes):
    docs = verify()
    hashes.update(PINS)
    for key, name, rule, prep, obs, claim, _ in cases():
        threshold = (
            key
            in ("triggerport", "entryangle", "turnescape", "turnprice", "turnbudget")
            or name == "loop_write"
        )
        add(
            key,
            rule,
            prep,
            obs,
            "finite charged comparisons"
            if name == "liftcheck"
            else "limiting process only"
            if name == "liftcost"
            else "fixed-count charged phase limit"
            if key == "chargelift"
            else "uniform weak circulation and two-step decay"
            if key == "chargedeath"
            else "finite uniform and spatial controls"
            if name == "frontsample"
            else "short continuation at first failure"
            if key == "firstspread"
            else "pathwise weak contact and scaled circulation bounds"
            if key == "wallbudget"
            else "reduced zero-carrier traversals"
            if name == "walltraverse"
            else "fixed-cell weak-tube contrast graph"
            if name in ("wallgraph", "wallvolume")
            else "side-three fixed encounter count"
            if key == "wallpassage"
            else "finite asynchronous comparisons"
            if name == "wallcheck"
            else "finite-cell finite-time corrected wave inversion"
            if name == "wallinverse"
            else "single side-three contact"
            if key == "railscatter"
            else "rational tangent and finite grid checks"
            if name == "railgaptest"
            else "local occupied-bank first integrals"
            if key == "railrigidity"
            else "finite contact controls only"
            if name == "railspatial"
            else "fixed-cell transverse first arrivals"
            if key == "railflux"
            else "reduced finite charged controls only"
            if name == "chargedcheck"
            else "uniform first charged impact"
            if key == "chargedturn"
            else "finite interval comparisons only"
            if name == "railskip"
            else "uniform-phase exit times for repeated scalar contacts"
            if key == "railreturn"
            else "finite native reversals only"
            if name == "railcheck"
            else "uniform scalar impact beyond the paired guard"
            if key == "railturn"
            else "joint Gaussian window and guarded entropy transfer"
            if key == "latecharge"
            else "interval and reduced Gaussian controls only"
            if name == "flightfit"
            else "iterated survival cost and conditional launch law"
            if key == "flightprice"
            else "reduced first failures and numerical quadrature only"
            if name == "flighttest"
            else "guarded weak dynamics on growing periodic cells"
            if key == "bulkflight"
            else "finite fitted-level bound and padded grid controls"
            if name == "specmesh"
            else "finite entropy and Jacobian controls only"
            if name == "speccheck"
            else "guarded empirical entropy and selection"
            if key == "localspectrum"
            else "finite modal and contact controls"
            if name == "idcheck"
            else "conditional circulation and periodic reconstruction"
            if key == "continuumid"
            else "finite matched and synthetic controls only"
            if name in ("bathcounts", "bathcheck")
            else "weak local laws on growing cones"
            if key == "bathlimit"
            else "finite state clock restrictions on mixing inputs"
            if key == "bathclock"
            else "rational section spectrum and bounded record velocities"
            if key == "recordband"
            else "resolved field, compact covectors and distance cutoff"
            if key == "recordfront"
            else "finite vacuum and nodal audit only"
            if name == "conecheck"
            else "complete local snapshot geometry and conditional label restrictions"
            if key == "fullcone"
            else "local records, track density and initial information cost"
            if key == "localrecord"
            else "four-array aperture and matched hidden scalar control"
            if key == "carrierpatch"
            else "carrier history, conditional yield and reconstruction"
            if key == "carrierrecord"
            else "fixed totals, carrier labels and reset compositions"
            if key == "chargeframe"
            else "measure consequences of the two rank arguments"
            if name in RANK_CONSEQUENCES
            else "two triple rank and trapped volume recurrence"
            if key == "clockreturn"
            else "shift geometry, word ranks and response exclusions"
            if key == "clockshift"
            else "conditional future streams and planted wrap comparison"
            if key == "renewmemory"
            else "free parity recurrence, isolated path and retrospective timing"
            if key == "reassembly"
            else "stationary event counts, conditional memory and threshold controls"
            if key == "eventclock"
            else "regular winding, offset rank and guarded widths"
            if key == "clockrank"
            else "joint emission, offset splitting and independent scalar read"
            if key == "jointbeat"
            else "symmetry, slow mean response and matched kick exit"
            if key == "beatrecord"
            else "quartet obstruction, launch volume and phase controls"
            if key == "beatbalance"
            else "bound clock preparations, filtered records and frozen motion"
            if key == "clockfamily"
            else "principal phase response, level concentration and trajectory instability"
            if key == "clockbalance"
            else "conditional source balance, reciprocal response and endpoint checks"
            if key == "sourcebalance"
            else "inertial and source calibrations, unlike orbits and slab controls"
            if key == "crossfall"
            else "two spatial bands, four hands and scalar startup"
            if key == "twovalley"
            else "isolated localized profiles at both centers"
            if key == "cornerbind"
            else "short relative cycles, mean instability or return derivatives"
            if key == "cycleescape"
            else "averaged mean, survivor conditions or complementary nodal modes"
            if key == "meanescape"
            else "instantaneous source, periodic residence, bulk density or reduced exits"
            if key == "chargefloor"
            else "alternating static fields, necessary gap windows or cell gap count"
            if key == "staticcell"
            else "signed triads, physical block growth or fixed-total neutral instability"
            if key == "neutralcell"
            else "hierarchical group limit, matched clock or Newton controls"
            if key == "massgroups"
            else "equal constituent trajectories or individual mass leakage"
            if key == "manyorbit"
            else "prepared phase, orbital deficit or two-orbit read rank"
            if key == "orbitclock"
            else "ordered binary orbit limit or period calibration"
            if key == "pairorbit"
            else "two-pattern linear growth or nonlinear mean exit"
            if key == "mixedexit"
            else "positive-density bound, neutral preparations or uniform instability"
            if key == "wavebulk"
            else "calibrated rest phase, varying gap or effective tuning"
            if key == "gapclock"
            else "one-section phase optimum or harmonic curvature"
            if key == "kickratio"
            else "slow envelope, inertia or first binding correction"
            if key == "slowgravity"
            else "small-charge minimizers, stability or static source ratio"
            if key == "wavebind"
            else "reciprocal exchange law or finite work check"
            if key == "wavework"
            else "positive path lower bound or prescribed translating heat source"
            if key == "heatwake"
            else "weak flight, calibrated ratio or conditional metric comparison"
            if key == "clockpath"
            else "scalar clocks, accumulated field or periodic raw comparison"
            if key == "sourceclock"
            else "coherent timing fit and separate edge bias"
            if key == "pulsedelay"
            else "finite-source induced response in the idle exterior"
            if key in ("restsignal", "lateband")
            else "static site count or competitor adjustment cost"
            if key == "layoutcost"
            else "thin defects, prepared grid or idle modal comparison"
            if key == "materialcone"
            else "stationary density or broad packet constraints"
            if key == "aperturebound"
            else "resolved upstream motion, port tests and front bounds"
            if key == "roughzero"
            else "finite source projection or homogeneous box obstruction"
            if key == "farcone"
            else "conditional weak motion or separate relaxed D1 control"
            if key == "slideprice"
            else "shellwise scattering and conditional kinetic balance"
            if key == "finitekick"
            else "compact remote preparations and paired spectra"
            if key == "compactkick"
            else "four observed channels and first velocity moments"
            if key == "quietkick"
            else "even local excess or polar asymptotic balance"
            if key == "turnmoment"
            else "asymptotic quadratic balance and isolated-event control"
            if key == "turnweight"
            else "sharp surface, weak current or separate shift control"
            if key == "bulkflux"
            else "joint Hessian and stationary packet restrictions"
            if key == "bulkprice"
            else "weak support comparison or finite compensated startup"
            if key == "birthprice"
            else "conditional variance with fixed two-arm prior"
            if key == "coldprice"
            else "postselection transfer and rare idle patches"
            if key == "idlepatch"
            else "idle cube and long wavelength restrictions"
            if key in ("cubeprice", "waveprice")
            else "conditional common price after competition"
            if key == "assemblyflow"
            else "calibrated limiting account or finite transfer comparison"
            if key in ("pricedflow", "priceextent")
            else "raw polynomial and algebraic restrictions or rational control"
            if key == "rawprice"
            else "continuous receiver price on a segment"
            if key == "drivenprice"
            else "one-way counterfactual cost obstruction"
            if key == "recordcost"
            else "conditional competition theorem or matched finite controls"
            if key == "coldcontact"
            else "cold response or oscillating comparator"
            if key == "coldtriad"
            else "warm receiver deadline or short native trial"
            if key == "pulsewait"
            else "signed triangle latch or short interface control"
            if key == "readytriad"
            else "passive identification or separate port forecast control"
            if key == "passiveport"
            else "conditional settled interaction recovery"
            if key == "loopratio"
            else "finite contact replay"
            if name == "line_interface"
            else "analytical reciprocal path extension"
            if key == "contactline"
            else "fixed remote sample count at shrinking resolution"
            if key == "readcapacity"
            else "isolated two-square events and quiet tails"
            if key == "orderrecord"
            else "calibrated field quotient"
            if key == "electricquotient"
            else "prepared mean shift and finite native control"
            if key == "meanread"
            else "analytical prepared detector"
            if key == "detector"
            else "calibrated density or conditional weighted rank"
            if key == "magneticsector"
            else "exact section range or entry bound"
            if key == "currentrange"
            else "quiet current projection or conditional startup rank"
            if key == "currentlocal"
            else "exact compact field or finite native control"
            if key in ("compactloop", "compactnative")
            else "prescribed square stability or finite native control"
            if key == "rawcurrent"
            else "analytical weak signal on infinite selected layout"
            if name.startswith("birth_")
            else "autonomous selector or finite competition control"
            if name.startswith("contest_")
            else "threshold selector limit or control"
            if threshold
            else "specified linear limit or control",
            claim,
            True,
            {
                "pins": {"harness": docs[key]["harness"]}
                if key == "rawprice"
                else {
                    "harness": docs[key]["harness"],
                    "orderrecord": PINS["orderrecord"],
                }
                if key == "contactline"
                else {key: PINS[key]}
                if key
                in ("compactloop", "electricquotient", "priceextent", "cubeprice")
                else {**docs[key]["pins"], "detector_arms.json": ARMS_PIN}
                if key == "detector"
                else {k + "/audit.json": PINS[k] for k in ("clockshift", "clockreturn")}
                if name in RANK_CONSEQUENCES
                else {"roughzero/audit.json": PINS["roughzero"]}
                if key == "recordfront"
                else {key: PINS[key]}
                if key == "recordband"
                else {key: PINS[key]}
                if key == "localspectrum"
                else {
                    k + "/audit.json": PINS[k]
                    for k in ("localspectrum", "localspectrum/cover")
                }
                if name == "specmesh"
                else {**docs[key]["pins"], "railturn/audit.json": PINS["railturn"]}
                if key == "railreturn"
                else {**docs[key]["pins"], "railturn/audit.json": PINS["railturn"]}
                if key == "chargedturn"
                else {
                    **docs[key]["pins"],
                    "railturn/audit.json": PINS["railturn"],
                    "chargedturn/audit.json": PINS["chargedturn"],
                }
                if key == "railflux"
                else {"railturn/audit.json": PINS["railturn"]}
                if key == "railrigidity"
                else docs[key]["pins"],
                "limit": "No fixed-amplitude independence or physical threshold result. Short numerical trials use the reduced recurrence without a roundoff enclosure."
                if key == "chargelift"
                else "Conditional on uniform weak trajectories. No survival premise is proved. The sixteen short histories test numerical sensitivity only."
                if key == "chargedeath"
                else "Local histogram and total fluctuation have different scale requirements. No indefinite continuation or microscopic classification follows."
                if key == "firstspread"
                else "Conditional on path bounds through observation. No survival estimate or initial spread guarantee. The archived comparison excludes 32 above-shrink launches."
                if key == "wallbudget"
                else "No uniformity in encounter count or rare selection. The long numerical controls have zero carrier and use free-flight skipping."
                if key == "wallpassage"
                else "Universal scattering is limited to side three. Finite-window inversion needs fixed initial excesses. No repeated full flights or all-time raw conclusion."
                if key == "railscatter"
                else "Requires invariance across feasible switches near the positive wall. Interior-only readings, smooth flat germs and varying auxiliary banks remain open."
                if key == "railrigidity"
                else "No arbitrary raw volume or growing-cell guarantee. The native segments stop before any long outgoing flight."
                if key == "railflux"
                else "First contact and its immediate interior flight only. No repeated charged law or spatially varying launch. Long trials use the reduced recurrence."
                if key == "chargedturn"
                else "Randomness is confined to the first phase in the probability law. Neither large-speed behavior nor charged or spatially varying populations are covered."
                if key == "railreturn"
                else "Prepared uniform inputs. No simultaneous rebound of a spatial population or conservation of a different raw cost is inferred."
                if key == "railturn"
                else "The common-age bound does not identify the late distribution. No survival after guard failure or sampling of rare histories follows from the finite controls."
                if key == "latecharge"
                else "Size first, then slow duration. No all-time survival, local particle selection or post-guard dynamics follows."
                if key == "flightprice"
                else "Bounded slow times under simultaneous size and amplitude scaling. Exit needs a transverse limiting crossing. No fixed-amplitude or post-guard prediction."
                if key == "bulkflight"
                else "An unconditional bound with zero on failure. Does not exclude a fine grid of nonvanishing covered width or quantify physical preparation cost."
                if name == "specmesh"
                else "No survival probability lower bound, vanishing-density conclusion or extension to topological labels is implied. The shell calculation uses the reciprocal section invariants."
                if key == "localspectrum"
                else "Symmetry preparations, diagnostic overwrites and contact launches are separate. No generic repair, selected circulation unit or all-time post-contact stability follows."
                if key == "continuumid"
                else "Finite checks do not establish the probability limit. No whole-field convergence, metric interpretation or arbitrary persistent phase input is covered."
                if key in ("bathlimit", "bathclock")
                else "A necessary exact-record condition. Transpose and physical speeds have opposite signs. No robust clock, approximate transport or nonlinear sufficiency follows."
                if key == "recordband"
                else "The auxiliary branch is algebraic. No selector or reference variation, speed of an actual body or uniform precision at arbitrary waits is inferred."
                if key == "recordfront"
                else "The modular checks do not certify nonlinear population behavior. The analytical conclusions require the stated sampling geometry and measure hypotheses. Rank does not imply independence."
                if key == "fullcone"
                else "Counting checks only. The local volume and entropy conclusions are analytical. No physical assembly, thermodynamic cost or conditional survival result follows."
                if key == "localrecord"
                else "Aperture estimates require a signal floor. Matching holds within each radius. No autonomous decoder or physical measurement tolerance is established."
                if key == "carrierpatch"
                else "Eligible fixed totals only. The two-site controls do not estimate yield or conditioning. The volume penalty requires a fixed initial law."
                if key == "carrierrecord"
                else "Comparison geometry on regular joint surfaces. Modular inputs provide finite algebraic checks only. No physical clock survival or arbitrary prescribed level follows."
                if key == "chargeframe"
                else "Analytical consequence only. The prior rank checks do not estimate constants. No uniformity in growing cells or shrinking masses or radii is inferred."
                if name in RANK_CONSEQUENCES
                else "Finite algebraic checks cover gaps through 34. The all-gap and volume conclusions use the proof. Neither attainment nor clock survival is established."
                if key == "clockreturn"
                else "Generic differential rank and common-domain response restrictions only. Finite words do not establish a clock or regularity on exceptional states."
                if key == "clockshift"
                else "Stationary conditional pairs only. No uniform mismatch floor, finite decoder or native generation of the extra rotation is established."
                if key == "renewmemory"
                else "Supplied parity preparation. Native records are finite. The timing comparison uses a retrospective threshold and establishes neither repair nor an independent clock."
                if key == "reassembly"
                else "Prefix and stationary transfer assumptions are required. Finite counts do not establish density limits or a physical observer."
                if key == "eventclock"
                else "Read regularity, unwrapping and physical transfer require independent evidence. The forward width fixes the carrier. The parity trials have finite durations."
                if key == "clockrank"
                else "The blank receiver uses a supplied geometry. Shifted fits use scaled data at prescribed frequencies. The blind control starts with a scalar wave."
                if key == "jointbeat"
                else "Constrained smallness and fixed scaled kick exits have different domains. Reduced histories include the omitted-feedback comparison."
                if key == "beatrecord"
                else "Fixed-cell necessary conditions only. Synthetic sums do not decide stability at active crossings."
                if key == "beatbalance"
                else "Stability concerns minimizing sets. All-time product clocks cannot interact across residues. Finite records use planted oscillators."
                if key == "clockfamily"
                else "Elementary principal phases on a fixed cell. Sampled triples give no history threshold or selection rule for composite clocks."
                if key == "clockbalance"
                else "The finite windows test scalar arithmetic alone. Transfer, impulse accounting and a blind absolute prediction need independent evidence."
                if key == "sourcebalance"
                else "Separate reduced controls and sequential mesh and orbital limits. Charge ratios assume one hand per band."
                if key == "crossfall"
                else "Infinite lattice comparison on bounded slow intervals. The finite panel checks one step only."
                if key == "twovalley"
                else "Existence by variational compactness. Algebra checks assume the Euler equation and do not test stability."
                if key == "cornerbind"
                else "Fixed cell with matter present at scale r. Finite matrices are linear controls. Same-total departure follows from the backward-history argument."
                if key == "cycleescape"
                else "Fixed cells and stated densities only. The reduced panel tests trajectories, not survival fractions. Exit concerns the paired sector."
                if key == "meanescape"
                else "Periodic totals and infinite density limits are distinct. Side lengths are necessary only. No native binary trial."
                if key == "chargefloor"
                else "Cell-specific necessary condition. No stability witness inside a window, common threshold across periods or evolving scalar result."
                if key == "staticcell"
                else "Fixed cell and constant interior scalar. Numerical checks cover triads and first variations. Nonlinear instability at equal totals uses the past-block proof."
                if key == "neutralcell"
                else "Ordered preparation limits, fixed durations and matched isolated groups. Cartesian and Jacobi checks are Newtonian only."
                if key == "massgroups"
                else "Continuum error rates on fixed intervals after the prepared mesh limit. No unequal single-profile conclusion or microscopic rate."
                if key == "manyorbit"
                else "Averaged calibrated correlation and analytic controls only. No onboard reader, full orbit simulation or exclusion of independent clocks."
                if key == "orbitclock"
                else "Prepared equal masses, ordered limits and bounded noncollision intervals. No finite native orbit replay, autonomous capture or infinite-time result."
                if key == "pairorbit"
                else "Uniform instability at each fixed amplitude in two invariant pattern families. No noise law, charge constraint or general population result."
                if key == "mixedexit"
                else "Extended populations in the exact section. No formation claim, general stability test or finite-energy instability."
                if key == "wavebulk"
                else "Exact calibrated phase tests only. No universal approximation floor, native selector or inference for nonphase clocks."
                if key == "gapclock"
                else "First displacement with fixed scalar data. Rational controls use nonstationary amplitudes. No sustained inertia or force measurement."
                if key == "kickratio"
                else "Dilute limit first, fixed slow times. No microscopic acceleration, autonomous boost, perpetual lattice travel or physical metric identification."
                if key == "slowgravity"
                else "Analytical small branch in the anchored topology. No native binding trial, raw perturbation stability, selection from random data or physical mass identification."
                if key == "wavebind"
                else "Exact paired sector. No raw stability or physical energy identification. The finite torus check does not test the infinite-lattice guard."
                if key == "wavework"
                else "Conditional source geometry. No translating native oscillator or identification of squared scalar norm with physical energy. A floored zero need not be exact."
                if key == "heatwake"
                else "Prepared weak signals and coherent access. Modal checks only. The empirical exclusion requires a separate common metric interpretation."
                if key == "clockpath"
                else "Separate relaxed scalar wiring with prepared reference sector. No generic raw stability, conserved total including scalar, free fall or universal clock rate."
                if key == "sourceclock"
                else "Calibrated moving-branch fit. No autonomous readout, speed change or global identification from finite phase samples."
                if key == "pulsedelay"
                else "Induced difference only. Fixed finite support in idle bulk. No random exterior, raw energy law or inference of autonomous train generation."
                if key in ("restsignal", "lateband")
                else "Resolved selector comparison only. No transient cost, universal coefficient or arbitrary time-dependent changes."
                if key == "layoutcost"
                else "Bounded macroscopic times for packet claims. Prepared grid distinct from idle plane waves. No raw material dynamics or physical calibration."
                if key == "materialcone"
                else "Stationary approximation and resolved iid packets on bounded macroscopic intervals. No raw transient, growing basis, permanent record floor or energy calibration."
                if key == "aperturebound"
                else "Upstream signal only. No construction of a moving core, physical speed calibration or empirical tail estimate from mere visibility."
                if key == "roughzero"
                else "No effective random scale or exclusion of growing apertures, independent downstream records or paths with uncontrolled excursions."
                if key == "farcone"
                else "Necessary conditions do not establish mobile minima. The relaxed D1 control does not calibrate mass or transfer to the 23-register law."
                if key == "slideprice"
                else "Conditional scattering and angular controls only. No measured recoil, momentum calibration, inferred mass or internal invisibility."
                if key == "finitekick"
                else "The exclusion radius is fixed before construction. No lead-time bound, aperture bound, independent-error tolerance or equality of full local fields."
                if key == "compactkick"
                else "Unlimited-time scattering comparison. Finite angular samples alone do not establish scattering, precision or mechanical recoil."
                if key == "quietkick"
                else "Finite active layout in idle exterior. No physical calibration or extrapolation to positive-density random bulk."
                if key == "turnmoment"
                else "No Taylor expansion at the trigger, no classification of arbitrary nonadditive balances or price beyond the tested small records."
                if key == "turnweight"
                else "No energy identification. Local current requires a separate continuity law. No all-time nonlinear estimate."
                if key == "bulkflux"
                else "Resolved packets are separate preparations. No physical energy interpretation, blanket stationary classification or nonlinear decay rate."
                if key == "bulkprice"
                else "The analytic extension applies only to transfer matrices. Weak independent intervals are a separate hypothesis from the nominal arms."
                if key == "birthprice"
                else "No open signal support assumed. Positive conditional variance need not hold on every draw. No experimental resolution guarantee."
                if key == "coldprice"
                else "Requires independent postselection restart access. Neither typical bulk price nor spontaneous restart follows."
                if key == "idlepatch"
                else "The scout omitted the returning scale between sections and was discarded. No conclusion against arbitrary nonlocal totals."
                if key in ("cubeprice", "waveprice")
                else "Exact real update on the specified lattice or tested periodic box. No tuning mechanism, spontaneous arm production or physical energy identification."
                if key == "assemblyflow"
                else "No radius uniform over growing volumes. Other calibrations remain open."
                if key == "priceextent"
                else "Proportional allocation is a convention. No receiver price, energy identification or limit error inferred from the panel."
                if key == "pricedflow"
                else "Exact full-dimensional tests do not exclude constrained signal sectors, rounded machines, or intrinsically nonlocal infinite-volume accounts."
                if key == "rawprice"
                else "Only receiver changes at identical upstream state. No comparison of different incident waves or claim against storage at equal total."
                if key == "drivenprice"
                else "Requires a common balance on both inputs and identical upstream successors. No universal energy identification."
                if key == "recordcost"
                else "Supplied geometry, reference rails and timing choice. The eight matched draws give no population estimate or late power conservation."
                if key == "coldcontact"
                else "Different layout guards for the two packets. Native horizons 46 and 80 only. No-self is a scalar comparison. No permanent single-arm inference."
                if key == "coldtriad"
                else "Prepared active receiver. Only the first 17 ticks ran natively. No convergence or cold-start inference."
                if key == "pulsewait"
                else "Exact latch and downstream growth are analytical. The finite placeholder check neither tests a full autonomous run nor resolves arbitrarily weak pulses."
                if key == "readytriad"
                else "Growing quiet experiments only for identification. Forecast uses independently computed kernels. No short fit, arbitrary hidden starts or autonomous learning."
                if key == "passiveport"
                else "Stationary changes or sufficiently separated plateaus. No instantaneous coupling read, off-axis classification or autonomous inference."
                if key == "loopratio"
                else "Added active medium. The pulse replay uses a placeholder. No full composed latency or uniform seed precision."
                if key == "contactline"
                else "One fixed remote channel and common spectators. No independent information count, time rate, practical precision or on-body bound."
                if key == "readcapacity"
                else "Local arithmetic through δ=.01. Isolation needs sufficiently small δ and accurate separated packets. No operating delay, usable noise floor or two-loop active scattering bound."
                if key == "orderrecord"
                else "All six signed rows. Conditioning deteriorates near DC. Hidden power needs separate access."
                if key == "electricquotient"
                else "Prepared means and supplied copies. Scout forecast miss retained. No automatic storage or long-time test."
                if key == "meanread"
                else "Reduced eight-section control only. No practical latency or precision, autonomous threshold circuit or permanent probe memory."
                if key == "detector"
                else "Unwrapped moments only. No assumed selection of the zero sector or identification with physical charge."
                if key == "magneticsector"
                else "E(J) includes nonlinear storage. Unlimited compact support size for sufficiency. Exact controls only."
                if key == "currentrange"
                else "Resolved layout continuity and finite startup rank use separate assumptions. No instantaneous return inferred."
                if key == "currentlocal"
                else "Exact section field and finite stencil checks concern distinct scopes. No inferred physical source."
                if key in ("compactloop", "compactnative")
                else "Infinite-lattice stability only. The finite periodic checks test signed returns, not stability."
                if key == "rawcurrent"
                else "Conditional analytical result. No uniform scale, pointwise current persistence or spontaneous wiring."
                if name.startswith("birth_")
                else "Autonomous competition on supplied wiring. Finite current fits do not establish full-space capture."
                if name.startswith("contest_")
                else ENTRY_LIMIT
                if threshold
                else LIMIT,
            },
            grade=GRADE,
            fact_id="linear_" + name,
        )


def review(check):
    return {
        prefix + name: check(rule, claim, prep=p, obs=obs, grade=GRADE)
        for _, name, rule, prep, obs, claim, bad in cases()
        for prefix, p in (("linear_", prep), ("wrong_linear_", bad))
    }
