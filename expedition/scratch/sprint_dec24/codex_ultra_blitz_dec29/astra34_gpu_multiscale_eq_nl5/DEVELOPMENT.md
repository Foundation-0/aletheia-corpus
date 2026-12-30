# NL5 development protocol

Compare the dilated MLP and three two-layer RF9 models on 768 new episodes per seed with validation filler and three writes plus a query. Keep NL4 as the reference. Select the RF9 model with most episodes with all four exact events, then most exact events, then source order. Same frozen model, initialization, examples, draw schedule and final update as the full fits. No final retrieval scores in selection. Refit the selected architecture with matched controls before the final sweep.
