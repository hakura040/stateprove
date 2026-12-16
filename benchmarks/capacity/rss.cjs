'use strict';
process.on('exit',()=>process.stderr.write('peakKiB='+process.resourceUsage().maxRSS+'\n'));
